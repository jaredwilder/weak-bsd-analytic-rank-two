"""ff_shot.py - one call per Frontier Formalizer whole-proof shot: compose, refuse, fire, read (kbk process 12-23).

MACHINE-GAP: python -m oracle.sequitur attack --shoot FILE.lean -> it fires a finished file; it cannot apply a capsule
replacement spec to a 4,700-line frozen-theorem base, check the frozen statement lines, and read the named holes back.
This tool composes the shot, then fires it through the run's own graph/om_fire.sh.

Replaces the hand loop measured on 12-23 (python compose -> statement check -> fire -> grep errors -> grep holes, 5-6
calls per shot, plus reruns on a wrong anchor count). Refusals, each before any kernel time:
  NEW EXISTS        the output file is already on disk (LAW ZERO)
  ANCHOR COUNT      a replacement's anchor occurs a different number of times than the spec says (prints near hits)
  DRIFT             a frozen statement line of FROZEN_FF_fullBSD_Q.lean is missing or out of order in the new file
  HOLE TEXT         sorry / admit / a top-level axiom in the new file's code

  python graph/ff_shot.py BASE.lean NEW.lean SPEC.json [--no-fire]
  SPEC = {"replace": [{"old": "...", "new": "...", "count": 3}], "lemmas": "<Lean text inserted before
          `end FullBSDQ.Formalizer.LatticeReal`>", "note": "<one comment line put under the theorem head>"}
  python graph/ff_shot.py --selftest
"""
from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import sys
import time


def git_bash() -> str:
    """the Git Bash that runs the fire scripts; a bare `bash` from a Windows subprocess can resolve to WSL's"""
    for c in (os.environ.get("FF_BASH"), r"C:\Program Files\Git\bin\bash.exe", r"C:\Program Files\Git\usr\bin\bash.exe"):
        if c and os.path.exists(c):
            return c
    return shutil.which("bash") or "bash"

HERE = os.path.dirname(os.path.abspath(__file__))
RUN = os.path.dirname(HERE)
FROZEN = os.path.join(RUN, "FROZEN_FF_fullBSD_Q.lean")
HEAD = "theorem fullBSD_Q (E : Affine ℚ) [E.IsElliptic] : NumberField.StrongBSD E := by\n"
LEMMA_END = "\nend FullBSDQ.Formalizer.LatticeReal\n"


def stmt_lines(text: str) -> list[str]:
    a = text.index("noncomputable def bsdQuotient")
    m = re.search(r"theorem fullBSD_Q[\s\S]*?:= by", text[a:])
    s = text[a:a + m.end()]
    s = re.sub(r"/-[\s\S]*?-/", "", s)
    s = re.sub(r"--[^\n]*", "", s)
    return [l.strip() for l in s.splitlines() if l.strip() and not l.strip().startswith("set_option maxHeartbeats")]


def drift(frozen_text: str, new_text: str) -> list[str]:
    fr, nw = stmt_lines(frozen_text), stmt_lines(new_text)
    it = iter(nw)
    missing = [l for l in fr if l not in set(nw)]
    in_order = all(any(l == x for x in it) for l in fr)
    return missing if missing else ([] if in_order else ["(frozen lines out of order)"])


def compose(base: str, spec: dict, stem_old: str, stem_new: str) -> str:
    s = base
    for r in spec.get("replace", []):
        n = s.count(r["old"])
        if n != r.get("count", 1):
            near = [m.start() for m in re.finditer(re.escape(r["old"].strip()[:24]), s)][:3]
            raise ValueError("ANCHOR COUNT %d != %d for %r; near hits at %s: %s" % (
                n, r.get("count", 1), r["old"][:60], near, [s[i:i + 60] for i in near]))
        s = s.replace(r["old"], r["new"])
    if spec.get("lemmas"):
        if s.count(LEMMA_END) != 1:
            raise ValueError("ANCHOR COUNT: `end FullBSDQ.Formalizer.LatticeReal` occurs %d times" % s.count(LEMMA_END))
        s = s.replace(LEMMA_END, "\n" + spec["lemmas"].rstrip("\n") + "\n" + LEMMA_END, 1)
    if spec.get("note"):
        if s.count(HEAD) != 1:
            raise ValueError("ANCHOR COUNT: theorem head occurs %d times" % s.count(HEAD))
        s = s.replace(HEAD, HEAD + "  -- " + spec["note"].strip() + "\n", 1)
    return s.replace(stem_old, stem_new)


def hole_text(s: str) -> bool:
    code = re.sub(r"--[^\n]*", "", re.sub(r"/-[\s\S]*?-/", "", s))
    return bool(re.search(r"\b(sorry|admit)\b|^\s*axiom\b", code, re.M))


def read_log(stem: str) -> dict:
    p = os.path.join(RUN, "logs", stem + ".log")
    t = open(p, encoding="utf-8", errors="replace").read() if os.path.exists(p) else ""
    errs = re.findall(r"^(%s\.lean:\d+:\d+: error[^\n]*)" % re.escape(stem), t, re.M)
    holes = sorted(set(re.findall(r"^case (Q2a_[A-Za-z0-9_]+)", t, re.M)))
    goals = {}
    for h in holes:
        i = t.find("case " + h + "\n")
        j = t.find("⊢", i)
        k = t.find("case ", j)
        goals[h] = " ".join(t[j:min(x for x in (k, j + 400) if x > 0)].split())[:300]
    return {"errors": errs, "holes": holes, "goals": goals, "log": p}


def main(argv: list[str]) -> int:
    if argv and argv[0] == "--selftest":
        return selftest()
    if argv and argv[0] == "--fire" and len(argv) > 1:
        return fire_and_read(argv[1])
    if len(argv) < 3:
        print(__doc__)
        return 2
    base, new, spec_p = argv[0], argv[1], argv[2]
    fire = "--no-fire" not in argv
    if os.path.exists(new):
        print("REFUSED NEW EXISTS:", new)
        return 2
    spec = json.load(open(spec_p, encoding="utf-8"))
    stem_old, stem_new = os.path.basename(base)[:-5], os.path.basename(new)[:-5]
    try:
        out = compose(open(base, encoding="utf-8").read(), spec, stem_old, stem_new)
    except ValueError as e:
        print("REFUSED", e)
        return 2
    d = drift(open(FROZEN, encoding="utf-8").read(), out)
    if d:
        print("REFUSED DRIFT:", d[:3])
        return 2
    if hole_text(out):
        print("REFUSED HOLE TEXT: sorry/admit/axiom in the shot's code")
        return 2
    open(new, "w", encoding="utf-8", newline="").write(out)
    print("WROTE %s (frozen statement lines intact)" % new, flush=True)
    return fire_and_read(new) if fire else 0


def fire_and_read(new: str) -> int:
    """fire an existing shot (after a hand edit) and print errors, holes, goals and the KERNEL line"""
    text = open(new, encoding="utf-8").read()
    d = drift(open(FROZEN, encoding="utf-8").read(), text)
    if d:
        print("REFUSED DRIFT:", d[:3])
        return 2
    if hole_text(text):
        print("REFUSED HOLE TEXT: sorry/admit/axiom in the shot's code")
        return 2
    stem_new = os.path.basename(new)[:-5]
    env = dict(os.environ, OM_SKIP_GATE="1")
    t0 = time.time()
    r = subprocess.run([git_bash(), os.path.join(HERE, "om_fire.sh").replace("\\", "/"), os.path.basename(new)],
                       cwd=RUN, env=env, capture_output=True, text=True, encoding="utf-8", errors="replace",
                       timeout=900)
    fire_txt = os.path.join(RUN, "logs", stem_new + ".fire.txt")
    open(fire_txt, "w", encoding="utf-8").write((r.stdout or "") + (r.stderr or ""))
    logp = os.path.join(RUN, "logs", stem_new + ".log")
    if not os.path.exists(logp) or os.path.getmtime(logp) < t0:
        print("NO KERNEL RUN: %s was not written by this fire (rc %s). Fire output:" % (logp, r.returncode))
        print(((r.stdout or "") + (r.stderr or ""))[-1500:])
        return 3
    rd = read_log(stem_new)
    print("ERRORS %d  HOLES %d: %s" % (len(rd["errors"]), len(rd["holes"]), " ".join(rd["holes"])))
    for h, g in rd["goals"].items():
        print("  GOAL %s | %s" % (h, g))
    print("KERNEL: " + (rd["errors"][0] if rd["errors"] else "CLEAN (no error lines in %s)" % rd["log"]))
    return 0 if r.returncode in (0, 1) else r.returncode


def selftest() -> int:
    frozen = ("noncomputable def bsdQuotient := 1\n" + HEAD + "  classical\n  exact x\n")
    base = frozen.replace("exact x", "exact (?A : T)") + LEMMA_END
    ok = []
    s = compose(base, {"replace": [{"old": "(?A : T)", "new": "(lem ?B : T)", "count": 1}],
                       "lemmas": "theorem lem : True := trivial", "note": "S1"}, "x", "y")
    ok.append("(lem ?B : T)" in s and "theorem lem" in s and "-- S1" in s)          # positive: spec applied
    try:
        compose(base, {"replace": [{"old": "(?A : T)", "new": "z", "count": 3}]}, "x", "y")
        ok.append(False)
    except ValueError:
        ok.append(True)                                                              # negative: wrong anchor count
    ok.append(drift(frozen, s) == [])                                                # positive: statement intact
    ok.append(drift(frozen, s.replace(HEAD, HEAD.replace("StrongBSD", "WeakBSD"))) != [])   # negative: drift caught
    ok.append(hole_text("theorem t : True := by\n  sorry\n"))                       # negative: sorry caught
    ok.append(not hole_text("-- sorry in a comment\ntheorem t : True := trivial\n"))  # positive: comment is fine
    print("selftest %d/%d" % (sum(ok), len(ok)))
    return 0 if all(ok) else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
