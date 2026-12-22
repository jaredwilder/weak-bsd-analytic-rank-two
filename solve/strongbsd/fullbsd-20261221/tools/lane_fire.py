"""LANE FIRE - fire one plain-Mathlib Lean file on the Wilder campaign box in ONE call (/kbk process 12-21 round 3).

push -> `lake env lean` in /root/proofs (Mathlib d13f23b7) -> wait -> log home to logs/<stem>.log -> errors grouped by section.
The lane never touches the parent's box (ssh7). Used for graph/topo_lane.lean (the Q4a topology quartet).

    python graph/lane_fire.py graph/topo_lane.lean [--slug S] [--timeout 1500]       selftest: --selftest
"""
import os
import re
import subprocess
import sys
import time
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
REPO = os.path.abspath(os.path.join(ROOT, "..", "..", ".."))
SLUG = "wilder-bsd-rank2-twisted-height-identity"
WILDER = os.path.join(REPO, "oracle", "tools", "wilder", "wilder.py")


def summarize(log_text, src_lines, stem):
    # Lean tags some errors: "error(lean.unknownIdentifier): ..." - the untagged-only pattern read 6 real errors as 0 (12-21)
    errs = [(int(n), m) for n, m in re.findall(r"%s\.lean:(\d+):\d+: error(?:\([^)]*\))?: ?([^\n]*)" % re.escape(stem), log_text)]
    marks = [(i + 1, l.strip()) for i, l in enumerate(src_lines) if re.match(r"(section |/-! ###)", l)]
    sec = lambda n: ([m for m in marks if m[0] <= n] or [(0, "head")])[-1][1][:40]
    return errs, Counter(sec(n) for n, _ in errs)


def box(cmd, slug, timeout=180):
    r = subprocess.run([sys.executable, WILDER, "exec", "--slug", slug, "--", cmd], cwd=REPO, capture_output=True,
                       text=True, encoding="utf-8", errors="replace", timeout=timeout)
    return "\n".join(l for l in r.stdout.splitlines() if not re.match(r"(EVENT|Have fun|BOX HAS)", l))


def fetch(remote, slug=SLUG, chunk=5000):
    """whole remote text file, intact: wilder.py exec prints only the last 6000 chars, so ship it gzip+base64 in chunks"""
    import base64, gzip
    n = int((box("gzip -c %s | base64 -w0 > /tmp/lanefetch.b64 && wc -c < /tmp/lanefetch.b64" % remote, slug) or "0").split()[-1])
    parts = [box("cut -c %d-%d /tmp/lanefetch.b64" % (i + 1, min(i + chunk, n)), slug).strip() for i in range(0, n, chunk)]
    blob = "".join(parts)
    assert len(blob) == n, "fetch lost bytes: %d of %d" % (len(blob), n)
    return gzip.decompress(base64.b64decode(blob)).decode("utf-8", "replace")


def fire(path, slug=SLUG, timeout=1500):
    rel = os.path.relpath(os.path.abspath(path), REPO).replace("\\", "/")
    stem = os.path.splitext(os.path.basename(path))[0]
    subprocess.run([sys.executable, WILDER, "push", "--slug", slug, "--paths", rel], cwd=REPO, check=True,
                   capture_output=True, timeout=300)
    remote, rlog = "/root/job/" + rel, "/root/lane_%s.log" % stem
    box("cd /root/proofs && rm -f %s && ( (timeout %d lake env lean %s > %s 2>&1; echo EXIT $? >> %s) </dev/null >/dev/null 2>&1 & )"
        % (rlog, timeout, remote, rlog, rlog), slug)
    t0 = time.time()
    while time.time() - t0 < timeout + 60:
        time.sleep(20)
        if re.search(r"(?m)^EXIT \d+", box("tail -1 %s" % rlog, slug, timeout=120)):
            break
    text = fetch(rlog, slug)
    os.makedirs(os.path.join(ROOT, "logs"), exist_ok=True)
    open(os.path.join(ROOT, "logs", stem + ".log"), "w", encoding="utf-8").write(text)
    src = open(path, encoding="utf-8").read().splitlines()
    errs, by = summarize(text, src, stem)
    print(f"LANE {stem}: {len(errs)} errors in {round(time.time() - t0)} s  " + "  ".join(f"{s}={c}" for s, c in by.most_common()))
    for n, m in errs[:40]:
        print(f"  L{n}: {m[:110]}")
    return errs


def selftest():
    src = ["import Mathlib", "section DVR", "a", "b", "end DVR", "section TopCurve", "c"]
    log = "x.lean:3:1: error: foo\nx.lean:4:2: error: bar\nx.lean:7:1: error: baz\nEXIT 1\n"
    errs, by = summarize(log, src, "x")
    assert [n for n, _ in errs] == [3, 4, 7] and by["section DVR"] == 2 and by["section TopCurve"] == 1, (errs, by)
    errs, by = summarize("x.lean:3:1: error(lean.unknownIdentifier): Unknown constant `Foo`\nEXIT 1\n", src, "x")
    assert [n for n, _ in errs] == [3], errs                       # tagged error must count
    errs, by = summarize("EXIT 0\n", src, "x")
    assert errs == [] and not by
    print("selftest 3/3")
    return True


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    if "--selftest" in sys.argv:
        sys.exit(0 if selftest() else 1)
    a = [x for x in sys.argv[1:] if not x.startswith("--")]
    slug = sys.argv[sys.argv.index("--slug") + 1] if "--slug" in sys.argv else SLUG
    to = int(sys.argv[sys.argv.index("--timeout") + 1]) if "--timeout" in sys.argv else 1500
    sys.exit(0 if not fire(a[0], slug, to) else 1)
