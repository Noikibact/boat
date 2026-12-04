# -*- coding: utf-8 -*-
"""BOAT RACE history builder v3.4.0 — isolated, offline validation only.
No network, production upload, cache mutation, or model training.
Requires lhafile for LZH input. New output directory required on every run.
"""
from __future__ import annotations
import argparse, csv, hashlib, json, math, re, sqlite3, zipfile
from collections import Counter
from datetime import date, datetime, timedelta
from pathlib import Path

VERSION = "3.4.0"
SAMPLE_DAYS = ["2021-12-04", "2022-06-01", "2024-01-01", "2026-09-27", "2026-10-30"]
START, END = date(2021,12,4), date(2026,12,3)
VENUES = {
    "01": ("桐生", ["桐生"]),
    "02": ("戸田", ["戸田"]),
    "03": ("江戸川", ["江戸川"]),
    "04": ("平和島", ["平和島"]),
    "05": ("多摩川", ["多摩川"]),
    "06": ("浜名湖", ["浜名湖"]),
    "07": ("蒲郡", ["蒲郡"]),
    "08": ("常滑", ["常滑"]),
    "09": ("津", [" 津 ", "津"]),
    "10": ("三国", ["三国"]),
    "11": ("びわこ", ["びわこ", "琵琶湖"]),
    "12": ("住之江", ["住之江"]),
    "13": ("尼崎", ["尼崎"]),
    "14": ("鳴門", ["鳴門"]),
    "15": ("丸亀", ["丸亀"]),
    "16": ("児島", ["児島"]),
    "17": ("宮島", ["宮島"]),
    "18": ("徳山", ["徳山"]),
    "19": ("下関", ["下関"]),
    "20": ("若松", ["若松"]),
    "21": ("芦屋", ["芦屋"]),
    "22": ("福岡", ["福岡"]),
    "23": ("唐津", ["唐津", "からつ"]),
    "24": ("大村", ["大村"]),
}

RACER_HEADERS = ["登録番号", "最新出走日"]
for p in ["30日", "90日", "365日", "3年", "5年"]:
    RACER_HEADERS += [
        f"{p}_出走", f"{p}_1着率", f"{p}_2連率", f"{p}_3連率",
        f"{p}_平均ST", f"{p}_ST偏差"
    ]

RACER_COURSE_HEADERS = [
    "登録番号", "コース",
    "365日_出走", "365日_1着率", "365日_2連率", "365日_3連率", "365日_平均ST",
    "5年_出走", "5年_1着率", "5年_2連率", "5年_3連率", "5年_平均ST",
]

RACER_VENUE_HEADERS = [
    "登録番号", "場コード", "会場",
    "365日_出走", "365日_1着率", "365日_2連率", "365日_3連率", "365日_平均ST",
    "5年_出走", "5年_1着率", "5年_2連率", "5年_3連率", "5年_平均ST",
]

VENUE_COURSE_HEADERS = [
    "場コード", "会場", "コース",
    "365日_出走", "365日_1着率", "365日_2連率", "365日_3連率", "365日_平均ST",
    "5年_出走", "5年_1着率", "5年_2連率", "5年_3連率", "5年_平均ST",
]

VENUE_COND_HEADERS = [
    "場コード", "会場", "コース", "風向コード", "風速帯",
    "5年_出走", "5年_1着率", "5年_2連率", "5年_3連率", "5年_平均ST",
]


def safe_year_shift(dt: date, years: int) -> date:
    try:
        return dt.replace(year=dt.year + years)
    except ValueError:
        return dt.replace(month=2, day=28, year=dt.year + years)


def daterange(start: date, end: date):
    cur = start
    while cur <= end:
        yield cur
        cur += timedelta(days=1)



ROW = re.compile(r"^  (\S[\S ])  ([1-6]) (\d{4}) ")
RACE = re.compile(r"^\s*(\d{1,2})R(?:\s|$)")
WIND = re.compile(r"風\s*(北東|南東|南西|北西|北|東|南|西|無風)\s*(\d+)\s*m\s*波")
RANKS = {f"0{i}" for i in range(1,7)} | {"K0","K1","S0","S1","S2","F0","F1","F","L0","L1","L"}


def parse_k_text(text, dt):
    lines = text.splitlines()
    if not lines or lines[0].strip() != "STARTK" or lines[-1].strip() != "FINALK":
        raise ValueError("STARTK/FINALK mismatch")
    rows, races, venues = [], [], set()
    block = None
    def finish(code, block):
        dates = [date(int(y),int(m),int(d)) for l in block for y,m,d in re.findall(r"(\d{4})/\s*(\d{1,2})/\s*(\d{1,2})",l)]
        if dates != [dt]: raise ValueError(f"{code}: date mismatch {dates}")
        payout, payout_text, detail, current, table = {}, {}, {}, None, False
        in_payout = False
        for l in block:
            if "[払戻金]" in l:
                if in_payout or payout: raise ValueError(f"{code}: duplicate payout")
                in_payout = True
                continue
            m = RACE.match(l)
            if m:
                r = int(m.group(1))
                if not 1 <= r <= 12: raise ValueError(f"{code}: invalid R {r}")
                if in_payout and len(payout)<12:
                    if r in payout: raise ValueError(f"{code}: duplicate payout R{r}")
                    payout_text[r]=l[m.end():].strip()
                    payout[r] = "cancelled" if re.match(r"中\s*止",l[m.end():].strip()) else "held"
                    if len(payout)==12: in_payout=False
                    continue
                w=WIND.search(l)
                if not w or "H" not in l: raise ValueError(f"{code}: unknown race header {l!r}")
                if r in detail: raise ValueError(f"{code}: duplicate detail R{r}")
                current=r; table=False
                wind, speed=w.group(1),int(w.group(2))
                band="0m" if speed==0 else "1-2m" if speed<=2 else "3-4m" if speed<=4 else "5m以上"
                detail[r]=[]
                continue
            if "着 艇 登番" in l:
                if current is None or table: raise ValueError(f"{code}: unexpected results table")
                table=True; continue
            m=ROW.match(l)
            if not m:
                if table and current is not None and detail[current] and not l.strip(): table=False
                continue
            if not table or current is None: raise ValueError(f"{code}: row outside results table")
            rank,boat,reg=m.groups(); rank=rank.strip()
            if rank not in RANKS: raise ValueError(f"{code} R{current}: unknown rank {rank}")
            course=l[38:39].strip(); st_raw=l[42:47].strip()
            if course and course not in "123456": raise ValueError(f"invalid course {l!r}")
            st=None
            if re.fullmatch(r"0\.\d{2}",st_raw): st=float(st_raw)
            elif not re.fullmatch(r"[KFL]\s*(?:\d?\.\d{0,2})?",st_raw): raise ValueError(f"invalid ST {st_raw!r}")
            if rank.startswith("0") and (not course or st is None): raise ValueError(f"missing course/ST {l!r}")
            detail[current].append((dt.isoformat(),code,VENUES[code][0],current,rank,int(rank) if rank.startswith("0") else None,int(boat),reg,l[13:20].strip(),int(course) if course else None,st,wind,speed,band,st_raw))
        if set(payout)!=set(range(1,13)): raise ValueError(f"{code}: payout roster incomplete")
        if set(detail)!={r for r,v in payout.items() if v=="held"}: raise ValueError(f"{code}: payout/detail mismatch")
        for r,status in sorted(payout.items()):
            rr=detail.get(r,[])
            if status=="held":
                if len(rr)!=6 or {x[6] for x in rr}!=set(range(1,7)) or len({x[7] for x in rr})!=6:
                    raise ValueError(f"{code} R{r}: invalid boat/reg counts")
                cs=[x[9] for x in rr if x[9] is not None]
                if len(cs)!=len(set(cs)): raise ValueError(f"{code} R{r}: duplicate courses")
                if not any(x[5]==1 for x in rr): raise ValueError(f"{code} R{r}: no winner (manual review)")
            races.append((dt.isoformat(),code,r,status,len(rr),payout_text[r]))
            rows.extend(rr)
    for l in lines[1:-1]:
        m=re.fullmatch(r"(\d{2})K(BGN|END)",l.strip())
        if m:
            c,kind=m.groups()
            if kind=="BGN":
                if block is not None or c not in VENUES or c in venues: raise ValueError(f"invalid start {l}")
                code=c; block=[]; venues.add(c)
            else:
                if block is None or c!=code: raise ValueError(f"invalid end {l}")
                finish(code,block); block=None
        elif block is not None: block.append(l)
        elif l.strip(): raise ValueError(f"unexpected outside venue: {l!r}")
    if block is not None or not venues: raise ValueError("incomplete archive")
    return rows,races


def decode_lzh(path,dt):
    import lhafile
    with_lha=lhafile.Lhafile(str(path))
    infos=with_lha.infolist()
    if len(infos)!=1 or infos[0].filename.upper()!=dt.strftime('K%y%m%d.TXT'):
        raise ValueError("unexpected archive member")
    return with_lha.read(infos[0].filename)


def ensure_db(conn):
    conn.executescript("""
    CREATE TABLE results(date TEXT NOT NULL, venue_code TEXT NOT NULL, venue_name TEXT NOT NULL,
      race_no INTEGER NOT NULL, rank_text TEXT NOT NULL, rank_num INTEGER, boat INTEGER NOT NULL CHECK(boat BETWEEN 1 AND 6),
      reg TEXT NOT NULL, racer_name TEXT, course INTEGER CHECK(course BETWEEN 1 AND 6), st REAL,
      wind_dir TEXT, wind_speed INTEGER, wind_band TEXT, st_raw TEXT,
      PRIMARY KEY(date,venue_code,race_no,boat));
    CREATE TABLE races(date TEXT, venue_code TEXT,race_no INTEGER,status TEXT,rows INTEGER,payout_text TEXT, PRIMARY KEY(date,venue_code,race_no));
    CREATE TABLE download_log(date TEXT PRIMARY KEY,status TEXT,rows INTEGER,message TEXT,updated_at TEXT);
    CREATE INDEX idx_results_reg_date ON results(reg,date);
    CREATE INDEX idx_results_reg_course_date ON results(reg,course,date);
    CREATE INDEX idx_results_reg_venue_date ON results(reg,venue_code,date);
    CREATE INDEX idx_results_venue_course_date ON results(venue_code,course,date);
    """)
def aggregate_map(conn, start_s, end_s, group_cols, extra_where=""):
    cols = ", ".join(group_cols)
    sql = f"""
    SELECT {cols},
           COUNT(*) AS starts,
           SUM(CASE WHEN rank_num=1 THEN 1 ELSE 0 END) AS wins,
           SUM(CASE WHEN rank_num BETWEEN 1 AND 2 THEN 1 ELSE 0 END) AS top2,
           SUM(CASE WHEN rank_num BETWEEN 1 AND 3 THEN 1 ELSE 0 END) AS top3,
           AVG(st) AS avg_st,
           AVG(st*st) AS avg_st2
    FROM results
    WHERE date BETWEEN ? AND ?
      AND course BETWEEN 1 AND 6
      {extra_where}
    GROUP BY {cols}
    """
    out = {}
    for row in conn.execute(sql, (start_s, end_s)):
        key_vals = row[:len(group_cols)]
        key = key_vals[0] if len(key_vals) == 1 else tuple(key_vals)
        starts, wins, top2, top3, avg_st, avg_st2 = row[len(group_cols):]
        if starts:
            out[key] = {
                "starts": int(starts),
                "win": wins * 100.0 / starts,
                "top2": top2 * 100.0 / starts,
                "top3": top3 * 100.0 / starts,
                "avg_st": avg_st,
                "std_st": (math.sqrt(max(avg_st2 - avg_st * avg_st, 0.0))
                           if avg_st is not None and avg_st2 is not None else None),
            }
    return out


def fmt_rate(v):
    return "" if v is None else round(v, 2)


def fmt_st(v):
    return "" if v is None else round(v, 3)


def stat5(s):
    if not s:
        return ["", "", "", "", ""]
    return [s["starts"], fmt_rate(s["win"]), fmt_rate(s["top2"]), fmt_rate(s["top3"]), fmt_st(s["avg_st"])]


def stat6(s):
    if not s:
        return ["", "", "", "", "", ""]
    return [s["starts"], fmt_rate(s["win"]), fmt_rate(s["top2"]), fmt_rate(s["top3"]),
            fmt_st(s["avg_st"]), fmt_st(s["std_st"])]


def write_csv(path: Path, headers, rows):
    with path.open("w", newline="", encoding="utf-8-sig") as f:
        w = csv.writer(f)
        w.writerow(headers)
        w.writerows(rows)


def build_outputs(conn, out_dir: Path, start: date, end: date):
    print("\n[集計] 検証専用CSV生成を開始します。")
    periods = {
        "30日": max(start, end - timedelta(days=29)),
        "90日": max(start, end - timedelta(days=89)),
        "365日": max(start, end - timedelta(days=364)),
        "3年": max(start, safe_year_shift(end, -3) + timedelta(days=1)),
        "5年": start,
    }

    # 選手
    latest = {r[0]: r[1] for r in conn.execute(
        "SELECT reg, MAX(date) FROM results WHERE date BETWEEN ? AND ? AND course BETWEEN 1 AND 6 GROUP BY reg",
        (start.isoformat(), end.isoformat())
    )}
    racer_stats = {}
    for label, st in periods.items():
        print(f"  - 選手 {label}")
        racer_stats[label] = aggregate_map(conn, st.isoformat(), end.isoformat(), ["reg"])

    regs = sorted(set(latest) | set(racer_stats["5年"]))
    racer_rows = []
    for reg in regs:
        row = [reg, latest.get(reg, "")]
        for label in ["30日", "90日", "365日", "3年", "5年"]:
            row += stat6(racer_stats[label].get(reg))
        racer_rows.append(row)
    write_csv(out_dir / "BR_history_racer.csv", RACER_HEADERS, racer_rows)

    # 選手×コース
    rc365 = aggregate_map(conn, periods["365日"].isoformat(), end.isoformat(),
                          ["reg", "course"], "AND course BETWEEN 1 AND 6")
    rc5 = aggregate_map(conn, start.isoformat(), end.isoformat(),
                        ["reg", "course"], "AND course BETWEEN 1 AND 6")
    rc_keys = sorted(set(rc365) | set(rc5), key=lambda x: (x[0], int(x[1])))
    rc_rows = [[k[0], k[1]] + stat5(rc365.get(k)) + stat5(rc5.get(k)) for k in rc_keys]
    write_csv(out_dir / "BR_history_racer_course.csv", RACER_COURSE_HEADERS, rc_rows)

    # 選手×会場
    rv365 = aggregate_map(conn, periods["365日"].isoformat(), end.isoformat(), ["reg", "venue_code"])
    rv5 = aggregate_map(conn, start.isoformat(), end.isoformat(), ["reg", "venue_code"])
    rv_keys = sorted(set(rv365) | set(rv5), key=lambda x: (x[0], x[1]))
    rv_rows = []
    for k in rv_keys:
        name = VENUES.get(k[1], ("", []))[0]
        rv_rows.append([k[0], k[1], name] + stat5(rv365.get(k)) + stat5(rv5.get(k)))
    write_csv(out_dir / "BR_history_racer_venue.csv", RACER_VENUE_HEADERS, rv_rows)

    # 会場×コース
    vc365 = aggregate_map(conn, periods["365日"].isoformat(), end.isoformat(),
                          ["venue_code", "course"], "AND course BETWEEN 1 AND 6")
    vc5 = aggregate_map(conn, start.isoformat(), end.isoformat(),
                        ["venue_code", "course"], "AND course BETWEEN 1 AND 6")
    vc_keys = sorted(set(vc365) | set(vc5), key=lambda x: (x[0], int(x[1])))
    vc_rows = []
    for k in vc_keys:
        name = VENUES.get(k[0], ("", []))[0]
        vc_rows.append([k[0], name, k[1]] + stat5(vc365.get(k)) + stat5(vc5.get(k)))
    write_csv(out_dir / "BR_history_venue_course.csv", VENUE_COURSE_HEADERS, vc_rows)

    # 会場×コース×風条件（現行v3.1.1では予備情報。将来拡張用）
    cond = aggregate_map(
        conn, start.isoformat(), end.isoformat(),
        ["venue_code", "course", "wind_dir", "wind_band"],
        "AND course BETWEEN 1 AND 6 AND wind_dir<>'' AND wind_band<>''"
    )
    cond_keys = sorted(cond, key=lambda x: (x[0], int(x[1]), x[2], x[3]))
    cond_rows = []
    for k in cond_keys:
        name = VENUES.get(k[0], ("", []))[0]
        cond_rows.append([k[0], name, k[1], k[2], k[3]] + stat5(cond[k]))
    write_csv(out_dir / "BR_history_venue_condition.csv", VENUE_COND_HEADERS, cond_rows)

    total_rows = conn.execute(
        "SELECT COUNT(*) FROM results WHERE date BETWEEN ? AND ?",
        (start.isoformat(), end.isoformat())
    ).fetchone()[0]
    race_count = conn.execute(
        """SELECT COUNT(*) FROM (
             SELECT date, venue_code, race_no
             FROM results
             WHERE date BETWEEN ? AND ?
             GROUP BY date, venue_code, race_no
           )""",
        (start.isoformat(), end.isoformat())
    ).fetchone()[0]
    days_ok = conn.execute(
        "SELECT COUNT(*) FROM download_log WHERE date BETWEEN ? AND ? AND status='OK'",
        (start.isoformat(), end.isoformat())
    ).fetchone()[0]

    meta_rows = [
        ["検証専用", "本番反映禁止"],
        ["履歴開始日", start.isoformat()],
        ["履歴終了日", end.isoformat()],
        ["作成日時", datetime.now().strftime("%Y-%m-%d %H:%M:%S")],
        ["ビルダーバージョン", VERSION],
        ["ソース", "BOAT RACE公式 競走成績ダウンロード(Kデータ)"],
        ["取得成功日数", days_ok],
        ["レース数", race_count],
        ["艇結果行数", total_rows],
        ["選手数", len(racer_rows)],
        ["選手コース組数", len(rc_rows)],
        ["選手会場組数", len(rv_rows)],
        ["会場コース組数", len(vc_rows)],
        ["会場条件組数", len(cond_rows)],
    ]
    write_csv(out_dir / "BR_history_meta.csv", ["項目", "値"], meta_rows)

    summary = (
        f"BOAT RACE 過去5年履歴ビルダー v{VERSION}\n"
        f"期間: {start.isoformat()} ～ {end.isoformat()}\n"
        f"取得成功日数: {days_ok}\n"
        f"レース数: {race_count}\n"
        f"艇結果行数: {total_rows}\n"
        f"選手数: {len(racer_rows)}\n"
        f"選手×コース: {len(rc_rows)}\n"
        f"選手×会場: {len(rv_rows)}\n"
        f"会場×コース: {len(vc_rows)}\n"
        f"会場条件: {len(cond_rows)}\n"
    )
    (out_dir / "BUILD_SUMMARY.txt").write_text(summary, encoding="utf-8")
    print("\n" + summary)
    print("[検証専用] 以下のCSVは本番にアップロードしないでください。")
    for name in [
        "BR_history_racer.csv",
        "BR_history_racer_course.csv",
        "BR_history_racer_venue.csv",
        "BR_history_venue_course.csv",
        "BR_history_venue_condition.csv",
        "BR_history_meta.csv",
    ]:
        print("  ", out_dir / name)





def run(args):
    out=Path(args.out); out.mkdir(parents=True,exist_ok=False)
    dates=[date.fromisoformat(x) for x in SAMPLE_DAYS] if args.mode=="sample" else list(daterange(START,END))
    if args.mode=="supplement": dates=list(daterange(date(2026,10,31),END))
    if args.mode=="all-samples": dates=[date.fromisoformat(x) for x in SAMPLE_DAYS]+list(daterange(date(2026,10,31),END))
    archives={}
    if args.cache_dir:
        for p in Path(args.cache_dir).rglob('*'):
            if p.is_file() and re.fullmatch(r'k\d{6}\.lzh',p.name,re.I):
                key=p.name.lower()
                if key in archives: raise ValueError(f"duplicate cached file {key}")
                archives[key]=p
    if args.supplement_zip:
        with zipfile.ZipFile(args.supplement_zip) as z:
            for n in z.namelist():
                key=Path(n).name.lower()
                if not re.fullmatch(r'k\d{6}\.lzh',key): continue
                p=out/'supplement'/key; p.parent.mkdir(exist_ok=True)
                if p.exists(): raise ValueError(f"duplicate supplement {key}")
                p.write_bytes(z.read(n)); archives[key]=p
    report={"version":VERSION,"mode":args.mode,"production_upload":False,"expected_days":len(dates),"days":[],"errors":[]}
    conn=sqlite3.connect(out/'boatrace_history_v34.sqlite'); ensure_db(conn)
    for dt in dates:
        key=dt.strftime('k%y%m%d.lzh')
        try:
            raw=decode_lzh(archives[key],dt)
            rows,races=parse_k_text(raw.decode('cp932'),dt)
            with conn:
                conn.executemany('INSERT INTO results VALUES('+','.join('?'*15)+')',rows)
                conn.executemany('INSERT INTO races VALUES(?,?,?,?,?,?)',races)
                conn.execute('INSERT INTO download_log VALUES(?,?,?,?,?)',(dt.isoformat(),'OK',len(rows),key,datetime.now().isoformat()))
            counts=Counter(r[4] for r in rows)
            report['days'].append({'date':dt.isoformat(),'archive_sha256':hashlib.sha256(archives[key].read_bytes()).hexdigest(),'member_sha256':hashlib.sha256(raw).hexdigest(),'venues':len({r[1] for r in races}),'held':sum(r[3]=='held' for r in races),'cancelled':sum(r[3]=='cancelled' for r in races),'rows':len(rows),'ranks':dict(counts)})
        except Exception as e:
            report['errors'].append({'date':dt.isoformat(),'error':str(e)})
            print(f'ERROR {dt}: {e}')
    report['ok_days']=len(report['days']); report['rows']=sum(x['rows'] for x in report['days']); report['held']=sum(x['held'] for x in report['days']); report['cancelled']=sum(x['cancelled'] for x in report['days'])
    report['unsettled_payout_races']=conn.execute("SELECT count(*) FROM races WHERE payout_text LIKE '%不成立%'").fetchone()[0]
    report['statistics_policy']='Preview only: exclude rows without valid course from starts; retain all raw rows and nonnumeric rank codes in DB; special result denominator not approved for production.'
    report['missing_course_rows']=conn.execute('SELECT count(*) FROM results WHERE course IS NULL').fetchone()[0]
    report['missing_st_rows']=conn.execute('SELECT count(*) FROM results WHERE st IS NULL').fetchone()[0]
    report['venues']=conn.execute('SELECT count(DISTINCT venue_code) FROM races').fetchone()[0]
    report['integrity_check']=conn.execute('PRAGMA integrity_check').fetchone()[0]
    report['passed']=not report['errors'] and report['integrity_check']=='ok' and report['rows']==report['held']*6 and report['ok_days']==len(dates)
    if args.mode=='full': report['passed']=report['passed'] and report['venues']==24
    if args.mode=='sample' and (report['rows'],report['held'])!=(4680,780): report['passed']=False
    if args.mode=='supplement' and (report['rows'],report['held'],report['cancelled'])!=(30138,5023,125): report['passed']=False
    if args.mode=='all-samples' and (report['rows'],report['held'],report['cancelled'])!=(34818,5803,125): report['passed']=False
    if report['passed']:
        preview=out/'VALIDATION_ONLY_CSV'; preview.mkdir()
        build_outputs(conn,preview,min(dates),max(dates))
    conn.close()
    (out/'audit.json').write_text(json.dumps(report,ensure_ascii=False,indent=2),encoding='utf-8')
    print(json.dumps({k:v for k,v in report.items() if k!='days'},ensure_ascii=False,indent=2))
    return 0 if report['passed'] else 1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--mode',choices=['sample','supplement','all-samples','full'],default='sample')
    p.add_argument('--cache-dir',type=Path)
    p.add_argument('--supplement-zip',type=Path)
    p.add_argument('--out',required=True)
    return run(p.parse_args())

if __name__=='__main__': raise SystemExit(main())
