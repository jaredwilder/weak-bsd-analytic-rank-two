"""CLOSE RATE - is the /solve parent closing THE FULL PROOF, and how fast? (/kbk process 12-21, round 1 instrument)

One call over every finished whole-theorem shot (logs/<X>_fullBSD_Q.log with an EXIT line):
  - per shot: time (log mtime), errors, the declared ?holes in the .lean and which of them the log reports
  - the hole-set timeline: when each named hole first appeared and when it last appeared
  - CLOSED holes (seen once, absent from every shot of the last LOOKBACK minutes) with the time they closed
  - OPEN holes in the best recent shot, each with its AGE (minutes since first seen) and fires spent while it stood
  - STALL: fires since the best hole set last changed

    python graph/close_rate.py [--since HH:MM] [--json OUT]      selftest: --selftest
"""
import json
import os
import re
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
HOLE = re.compile(r"\?([A-Za-z][A-Za-z0-9_]*)'?")
CASE = re.compile(r"(?m)^case ([A-Za-z][A-Za-z0-9_]*)'?")
ERR = re.compile(r": error")
RENAME_WINDOW = 600   # s


def norm(h):
    return h.rstrip("'")


# round 3 (12-22): a relabel can change the family too (leading_ratio_rational_every_rank -> Q2a_real_derivative_form
# kept the same `have hq : ... = (q : ℂ) * Ω * Reg` and was counted PROVED). The statement fingerprint is the type of
# the `have` whose `:=` the hole sits under (last 80 non-space chars of the type), so a renamed statement is caught.
HAVE = re.compile(r"have\s+[A-Za-z0-9_']*\s*:\s*((?:(?!have\s)[\s\S]){1,900}?)\s:=")


def fingerprints(body):
    fp = {}
    for m in HOLE.finditer(body):
        h = norm(m.group(1))
        if h == "_":
            continue
        last = None
        for hm in HAVE.finditer(body, max(0, m.start() - 1500), m.start()):
            last = hm
        if last is not None and m.start() - last.end() <= 1200:
            fp[h] = re.sub(r"\s+", "", last.group(1))[-80:]
    return fp


def shot_rows(root=ROOT, since=None):
    rows = []
    logs = os.path.join(root, "logs")
    for fn in os.listdir(logs) if os.path.isdir(logs) else []:
        if not fn.endswith("_fullBSD_Q.log"):
            continue
        p = os.path.join(logs, fn)
        txt = open(p, encoding="utf-8", errors="replace").read()
        if not re.search(r"(?m)^EXIT", txt):          # mid-write or killed: not a finished fire
            continue
        name = fn[: -len("_fullBSD_Q.log")]
        lean = os.path.join(root, name + "_fullBSD_Q.lean")
        body = re.sub(r"--[^\n]*", "", open(lean, encoding="utf-8", errors="replace").read()) if os.path.exists(lean) else ""
        declared = {norm(h) for h in HOLE.findall(body) if h != "_"}
        reported = {norm(h) for h in CASE.findall(txt)}
        t = os.path.getmtime(p)
        if since is not None and t < since:
            continue
        rows.append({"shot": name, "t": t, "errors": len(ERR.findall(txt)),
                     "holes": sorted(declared | reported), "masked": sorted(declared - reported),
                     "fp": fingerprints(body)})
    rows.sort(key=lambda r: r["t"])
    return rows


def analyse(rows, now=None, lookback_min=30):
    now = now or (rows[-1]["t"] if rows else time.time())
    first, last, fires_while = {}, {}, {}
    for r in rows:
        for h in r["holes"]:
            first.setdefault(h, r["t"])
            last[h] = r["t"]
    recent = [r for r in rows if r["t"] >= now - lookback_min * 60] or rows[-1:]
    best = min(recent, key=lambda r: (r["errors"], len(r["holes"]))) if recent else None
    open_now = set(best["holes"]) if best else set()
    seen_recent = set().union(*[set(r["holes"]) for r in recent]) if recent else set()
    closed = sorted(((h, last[h]) for h in first if h not in seen_recent), key=lambda x: x[1])
    for h in open_now:
        fires_while[h] = sum(1 for r in rows if r["t"] >= first[h])
    # stall: fires since the best-so-far hole set last changed
    stall, prev = 0, None
    for r in rows:
        key = tuple(r["holes"])
        stall = stall + 1 if key == prev else 0
        prev = key
    span_h = max((rows[-1]["t"] - rows[0]["t"]) / 3600, 1e-9) if len(rows) > 1 else 1e-9
    # round 2: a hole that vanished while a NEW hole of the same family (prefix before the first '_') first appeared
    # within RENAME_WINDOW of its last sighting was relabelled, not proved
    fam = lambda h: h.split("_")[0]
    fp_last, fp_by = {}, {}
    for r in rows:
        for h, f in (r.get("fp") or {}).items():
            fp_last[h] = f
            fp_by.setdefault(f, set()).add(h)
    def renamed(h, t):
        if any(fam(n) == fam(h) and n != h and abs(first[n] - t) <= RENAME_WINDOW for n in first):
            return True
        # same statement (or one containing it: `∃ q, X = q·Ω·Reg` -> `X = (Sha·Tam/tors²)·Ω·Reg` is absorbed, not
        # proved), still carried later under another name
        f = fp_last.get(h)
        if f and len(f) >= 12 and any(n != h and last.get(n, 0) > t and (g in f or f in g)
                                      for g, ns in fp_by.items() if len(g) >= 12 for n in ns):
            return True
        # positive evidence only: in the first fire after its last sighting, no hole may be new to the whole run
        # (a hole that vanishes while a brand-new hole appears was replaced by a reshaped statement, not proved;
        # 12-22: R1c_higher_rank_leading_term / GZ_rank2_core had been counted PROVED that way)
        nxt = next((r for r in rows if r["t"] > t), None)
        return bool(nxt) and any(first[n] == nxt["t"] for n in nxt["holes"])
    # hand-read verdicts (graph/close_rate_overrides.json) win over the rules: a statement abandoned with a route
    # change looks exactly like a proof to any rule that only sees hole names (12-22: M8b1 / M8b2c)
    op = os.path.join(HERE, "close_rate_overrides.json")
    over = {k: v for k, v in (json.load(open(op, encoding="utf-8")) if os.path.exists(op) else {}).items()
            if not k.startswith("_")}
    closed_rows = [{"hole": h, "closed_after": time.strftime("%H:%M", time.localtime(t)),
                    "how": (over.get(h) or {}).get("how") or ("renamed" if renamed(h, t) else "proved")}
                   for h, t in closed]
    proved = [c for c in closed_rows if c["how"] == "proved"]
    return {"fires": len(rows), "span_h": round(span_h, 2), "best": best,
            "closed": closed_rows, "proved": len(proved), "renamed": len(closed_rows) - len(proved),
            "closed_per_h": round(len(closed) / span_h, 2), "proved_per_h": round(len(proved) / span_h, 2),
            "open": [{"hole": h, "age_min": round((now - first[h]) / 60), "fires": fires_while[h]}
                     for h in sorted(open_now, key=lambda h: first[h])],
            "stall_fires": stall}


def report(a):
    b = a["best"]
    print(f"CLOSE RATE: {a['fires']} finished fires over {a['span_h']} h; {len(a['closed'])} holes gone = "
          f"{a['proved']} PROVED ({a['proved_per_h']}/h) + {a['renamed']} renamed; stall {a['stall_fires']} fires")
    if b:
        print(f"BEST recent: {b['shot']} {time.strftime('%H:%M', time.localtime(b['t']))} errors={b['errors']} "
              f"holes={len(b['holes'])} masked={b['masked']}")
    print("OPEN (oldest first):")
    for o in a["open"]:
        print(f"  {o['hole']:<38} open {o['age_min']:>4} min, {o['fires']:>3} fires")
    print("PROVED (last 12):", ", ".join(f"{c['hole']}@{c['closed_after']}" for c in a["closed"] if c["how"] == "proved")[-900:])


def selftest():
    import tempfile
    with tempfile.TemporaryDirectory() as d:
        os.mkdir(os.path.join(d, "logs"))
        def shot(name, holes, reported, errs, t):
            open(os.path.join(d, name + "_fullBSD_Q.lean"), "w").write("\n".join("  refine ?%s" % h for h in holes))
            lp = os.path.join(d, "logs", name + "_fullBSD_Q.log")
            open(lp, "w").write("".join("x.lean:1:1: error: unsolved goals\ncase %s\n" % h for h in reported)
                                + "x: error\n" * max(0, errs - len(reported)) + "EXIT 1\n")
            os.utime(lp, (t, t))
        shot("A", ["H1", "H2", "H3"], ["H1", "H2", "H3"], 3, 1000)
        shot("B", ["H2", "H3"], ["H2", "H3"], 2, 2000)
        shot("C", ["H2", "H3"], ["H2"], 1, 3000)            # H3 declared but not reported: masked
        open(os.path.join(d, "logs", "D_fullBSD_Q.log"), "w").write("x: error\n")   # no EXIT: ignored
        rows = shot_rows(d)
        assert [r["shot"] for r in rows] == ["A", "B", "C"], rows
        a = analyse(rows, now=3000, lookback_min=20)
        assert [c["hole"] for c in a["closed"]] == ["H1"], a["closed"]                  # closed once gone
        assert a["best"]["shot"] == "C" and a["best"]["masked"] == ["H3"], a["best"]    # masked hole still counts open
        assert {o["hole"] for o in a["open"]} == {"H2", "H3"} and a["stall_fires"] == 1, a
        assert a["proved"] == 1 and a["renamed"] == 0, a      # positive control: H1 vanished, no same-family newcomer
        shot("E", ["Q_new", "H2", "H3"], ["Q_new", "H2", "H3"], 3, 3100)     # Q_old -> Q_new relabel inside 10 min
        shot("F", ["Q_old", "H2", "H3"], ["Q_old", "H2", "H3"], 3, 2900)
        a2 = analyse(shot_rows(d), now=3100, lookback_min=2)
        hw = {c["hole"]: c["how"] for c in a2["closed"]}
        assert hw.get("Q_old") == "renamed" and hw.get("H1") == "proved", hw   # negative control: a relabel is not a proof
    with tempfile.TemporaryDirectory() as d:     # round 3: cross-family relabel caught by the statement fingerprint
        os.mkdir(os.path.join(d, "logs"))
        def shot2(name, body, t):
            open(os.path.join(d, name + "_fullBSD_Q.lean"), "w", encoding="utf-8").write(body)
            lp = os.path.join(d, "logs", name + "_fullBSD_Q.log")
            open(lp, "w").write("x: error\nEXIT 1\n")
            os.utime(lp, (t, t))
        hq = "  have hq : trailing L 1 =\n      (q : C) * period * regulator := "
        shot2("G", hq + "?leading_ratio\n  have hz : z = 0 := ?zero_fact\n", 1000)
        shot2("H2", hq + "?leading_ratio\n  have hz : z = 0 := by simp\n", 3000)   # zero_fact closed, nothing new
        shot2("H", hq + "(by rw [x]; exact ?Q2a_real_form)\n", 5000)      # new family, same statement, 33 min later
        hw3 = {c["hole"]: c["how"] for c in analyse(shot_rows(d), now=5000, lookback_min=5)["closed"]}
        assert hw3.get("leading_ratio") == "renamed", hw3          # positive control: the 21:33 miscount
        assert hw3.get("zero_fact") == "proved", hw3               # negative control: a different statement still counts
    print("selftest 8/8")
    return True


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    if "--selftest" in sys.argv:
        sys.exit(0 if selftest() else 1)
    since = None
    if "--since" in sys.argv:
        hh, mm = sys.argv[sys.argv.index("--since") + 1].split(":")
        lt = time.localtime()
        since = time.mktime((lt.tm_year, lt.tm_mon, lt.tm_mday, int(hh), int(mm), 0, 0, 0, -1))
    a = analyse(shot_rows(since=since))
    report(a)
    if "--json" in sys.argv:
        json.dump(a, open(sys.argv[sys.argv.index("--json") + 1], "w", encoding="utf-8"), indent=1, default=str)
