"""shot_stream.py - one-call loader over every real fullBSD_Q fire of the /solve strong-BSD parent.

Per fire (logs/<SHOT>_fullBSD_Q.log, time = log mtime): error count, named holes (`case` lines),
non-hole residual signature, the shot's own intent line (`-- <SHOT> (step ...)`), and the hole
FAMILY the fire worked on (from the intent text).  Then:
  * seam streaks: consecutive fires whose non-hole residual signature is identical (a loop),
  * fires per family: where the fire budget went (classical plumbing vs frontier),
  * frontier touch: fires whose intent names a frontier hole (M8b2 / Q2a / rank >= 2),
  * time per fire and idle gaps.
Usage:  python graph/shot_stream.py [--since HH:MM] [--json OUT]      selftest: --selftest
"""
import json, os, re, sys, datetime

D = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LOGS = os.path.join(D, "logs")

FAMILIES = [  # (family, regex over intent + newly named holes); first match wins
    ("FRONTIER r>=2", r"M8b2|rank.?(>=|≥) ?2|rank_ge_two|Q2a|p-part|higher.?rank|frontier"),
    ("RANK 1 (Gross-Zagier)", r"M8b1|rank.?one|gross|zagier|heegner"),
    ("RANK 0 (Manin-Drinfeld)", r"M8a|manin|modular.?symbol|period.?ratio|L\(E,1\)"),
    ("TAMAGAWA Q4a", r"Q4a|E0|E₀|tamagawa|negation|negY|nonsingular|add.?closed|finite.?index|integral model|coefficient"),
    ("SEAM / instance", r"seam|instance|Subsingleton|spelling|congr|algebra"),
    ("CLASSICAL Q3 / analytic", r"Q3|LSeries|conj|positiv|period|regulator|Tower|real"),
]


def read(p):
    return open(p, encoding="utf-8", errors="replace").read()


def parse_log(text, shot):
    blocks = re.split(r"(?=^%s_fullBSD_Q\.lean:\d+:\d+: error)" % re.escape(shot), text, flags=re.M)
    errs, named, residual = 0, [], []
    for b in blocks:
        m = re.match(r"%s_fullBSD_Q\.lean:(\d+):(\d+): error[^:]*: ?(.*)" % re.escape(shot), b)
        if not m:
            continue
        errs += 1
        cases = re.findall(r"^case (\S+)", b, re.M)
        hole = [c for c in cases if re.match(r"[A-Z]\w*", c)]
        if hole:
            named += hole
        else:
            msg = re.sub(r"\d+", "N", m.group(3))[:60]
            residual.append(msg + ("|" + ",".join(sorted(set(re.sub(r"\d", "", c) for c in cases))) if cases else ""))
    return errs, sorted(set(named)), sorted(set(residual))


def intent(shot):
    p = os.path.join(D, shot + "_fullBSD_Q.lean")
    if not os.path.exists(p):
        return ""
    m = re.search(r"^\s*-- %s \(([^\n]*)" % re.escape(shot), read(p), re.M)
    return m.group(1)[:140] if m else ""


def family(txt):
    for name, rx in FAMILIES:
        if re.search(rx, txt, re.I):
            return name
    return "OTHER"


def load(since=None):
    rows = []
    for f in os.listdir(LOGS):
        m = re.match(r"([A-Z][A-Za-z0-9]*)_fullBSD_Q\.log$", f)
        if not m:
            continue
        shot = m.group(1)
        t = datetime.datetime.fromtimestamp(os.path.getmtime(os.path.join(LOGS, f)))
        if since and t.strftime("%H:%M") < since:
            continue
        text = read(os.path.join(LOGS, f))
        if not re.search(r"^EXIT \d+", text, re.M):
            continue  # still being written by fire.sh (K3 read "0 errors" mid-write, 12-21 17:55)
        errs, named, residual = parse_log(text, shot)
        it = intent(shot)
        rows.append(dict(shot=shot, t=t.strftime("%H:%M:%S"), errors=errs, named=named,
                         residual=residual, intent=it, family=family(it)))
    rows.sort(key=lambda r: r["t"])
    # seam streaks: identical non-empty residual signature on consecutive fires
    streaks, cur = [], []
    for r in rows:
        sig = tuple(r["residual"])
        # a loop = same residual signature AND no drop in error count (R2a 32 -> R2b 32 -> R3 26 is progress, not a loop)
        if sig and cur and tuple(cur[-1]["residual"]) == sig and r["errors"] >= cur[-1]["errors"]:
            cur.append(r)
        else:
            if len(cur) >= 2:
                streaks.append(cur)
            cur = [r] if sig else []
    if len(cur) >= 2:
        streaks.append(cur)
    return rows, streaks


def report(rows, streaks):
    print(f"fires: {len(rows)}")
    fam = {}
    for r in rows:
        fam.setdefault(r["family"], []).append(r["shot"])
    print("\nFIRES PER FAMILY (where the fire budget went):")
    for k, v in sorted(fam.items(), key=lambda kv: -len(kv[1])):
        print(f"  {len(v):3d}  {k:26s} {' '.join(v[-8:])}")
    clean = [r for r in rows if r["errors"] and not r["residual"]]
    print(f"\nfires whose every error is a named hole: {len(clean)} / {len(rows)}")
    print("SEAM STREAKS (same non-hole residual on consecutive fires):")
    for s in streaks:
        print(f"  {len(s)} fires {s[0]['shot']}..{s[-1]['shot']} ({s[0]['t']}-{s[-1]['t']}): {s[0]['residual'][0][:90]}")
    if rows:
        ts = [datetime.datetime.strptime(r["t"], "%H:%M:%S") for r in rows]
        gaps = [(ts[i + 1] - ts[i]).total_seconds() for i in range(len(ts) - 1)]
        if gaps:
            gaps_s = sorted(gaps)
            print(f"\nseconds between fires: median {gaps_s[len(gaps_s)//2]:.0f}, max {max(gaps):.0f}")
    last = rows[-1] if rows else None
    if last:
        print(f"\nNEWEST {last['shot']} {last['t']}: {last['errors']} errors; holes {', '.join(last['named'])}")
        print(f"  residual: {last['residual'] or 'none'}")


def selftest():
    log = ("X_fullBSD_Q.lean:10:4: error: unsolved goals\ncase M8b2_rank_ge_two_rationality\n⊢ True\n"
           "X_fullBSD_Q.lean:20:4: error: unsolved goals\ncase e'_3.a₁\n⊢ True\n"
           "X_fullBSD_Q.lean:30:4: error: Tactic `rfl` failed\n")
    e, n, r = parse_log(log, "X")
    ok = [e == 3, n == ["M8b2_rank_ge_two_rationality"], len(r) == 2,
          family("M8b2 frontier at rank 2") == "FRONTIER r>=2", family("E0 negation, negY") == "TAMAGAWA Q4a",
          family("Ω ≠ 0 in the rank-0 block; L(E,1)/Ω") == "RANK 0 (Manin-Drinfeld)"]
    print(f"selftest {sum(ok)}/{len(ok)}")
    return all(ok)


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    if "--selftest" in sys.argv:
        sys.exit(0 if selftest() else 1)
    since = sys.argv[sys.argv.index("--since") + 1] if "--since" in sys.argv else None
    rows, streaks = load(since)
    report(rows, streaks)
    if "--json" in sys.argv:
        json.dump(dict(rows=rows, streaks=[[r["shot"] for r in s] for s in streaks]),
                  open(sys.argv[sys.argv.index("--json") + 1], "w", encoding="utf-8"), ensure_ascii=False, indent=1)
