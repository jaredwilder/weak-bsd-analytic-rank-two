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
    if argv and argv[0] == "derive":
        return derive(argv[1:])
    if argv and argv[0] == "--fire" and len(argv) > 1:
        targets = fire_targets(argv)
        if len(targets) == 1:
            return fire_and_read(targets[0], headlines="--headlines" in argv)
        return fire_many(targets)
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
    hl = head_line(out)
    if hl:
        print("HEAD-EDIT old_string line 2 (copy exactly): %s" % hl[:60], flush=True)
    return fire_and_read(new) if fire else 0


def script_race(out: str) -> bool:
    """the fire script itself failed to parse (bash read it while another session was writing it)"""
    return "om_fire.sh: line" in out and "syntax error" in out


def head_line(text: str) -> str:
    """the exact line under the frozen theorem head (the note), so the head Edit never guesses its text (12-23: eight
    Edits missed because the note's tag was upper-cased)"""
    i = text.find(HEAD)
    if i < 0:
        return ""
    rest = text[i + len(HEAD):]
    return rest.split("\n", 1)[0]


def derive_spec(spec: dict, subs: list[tuple[str, str]], note: str | None = None) -> dict:
    """apply literal substitutions to every replacement's NEW text (and the note); refuse a substitution that matches
    nothing, so a repair spec can never silently equal its parent (the hand-written python copy loop, 10x this session)"""
    out = json.loads(json.dumps(spec))
    for old, new in subs:
        hits = sum(r["new"].count(old) for r in out.get("replace", []))
        if hits == 0:
            raise ValueError("SUB MATCHES NOTHING: %r" % old)
        for r in out["replace"]:
            r["new"] = r["new"].replace(old, new)
    if note:
        out["note"] = note
    return out


def derive(args: list[str]) -> int:
    """derive SPEC.json NEW.json 'OLD=>NEW' ... [--note TEXT]: a repair spec from a parent spec in one call"""
    if len(args) < 3:
        print("usage: ff_shot.py derive SPEC.json NEW.json 'OLD=>NEW' ... [--note TEXT]")
        return 2
    src, dst = args[0], args[1]
    if os.path.exists(dst):
        print("REFUSED NEW EXISTS:", dst)
        return 2
    note, subs, rest = None, [], args[2:]
    if "--note" in rest:
        i = rest.index("--note")
        note = rest[i + 1]
        rest = rest[:i] + rest[i + 2:]
    for s in rest:
        if "=>" not in s:
            print("REFUSED BAD SUB (need OLD=>NEW):", s)
            return 2
        a, b = s.split("=>", 1)
        subs.append((a.encode().decode("unicode_escape") if "\\n" in a else a,
                     b.encode().decode("unicode_escape") if "\\n" in b else b))
    try:
        out = derive_spec(json.load(open(src, encoding="utf-8")), subs, note)
    except ValueError as e:
        print("REFUSED", e)
        return 2
    json.dump(out, open(dst, "w", encoding="utf-8"), ensure_ascii=False, indent=1)
    print("DERIVED %s from %s (%d substitution(s))" % (dst, src, len(subs)))
    return 0


def fire_targets(argv: list[str]) -> list[str]:
    """`--fire A.lean B.lean ...` -> the shot files, in order, each named literally (the combo hook matches them)"""
    return [a for a in argv[1:] if a.endswith(".lean")]


def fire_many(targets: list[str]) -> int:
    """fire several shots at once (one thread each, om_fire runs them in parallel on the box) and print, per shot,
    its ERRORS line, every error headline (one line each), and its KERNEL line - one call, no shell loop, no pipes"""
    import concurrent.futures as cf

    def one(t: str) -> tuple[str, int, str]:
        # each shot in its own child process: stdout is per process, so outputs can never interleave
        # (redirect_stdout is process-wide and collided across threads - caught live 12-23)
        if not os.path.exists(t):                   # one bad shot never sinks the volley
            return t, 2, "REFUSED MISSING: %s" % t
        r = subprocess.run([sys.executable, os.path.abspath(__file__), "--fire", t, "--headlines"],
                           capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=1500,
                           env=dict(os.environ, PYTHONUTF8="1"))
        return t, r.returncode, (r.stdout or "") + (r.stderr or "")[-800:]

    with cf.ThreadPoolExecutor(max_workers=len(targets)) as ex:
        results = list(ex.map(one, targets))
    worst = 0
    for t, rc, out in results:
        print("== %s" % t)
        print(out.rstrip())
        worst = max(worst, rc)
    print("FIRED %d: %s" % (len(results), " ".join("%s=%s" % (os.path.basename(t)[:-5],
          (re.search(r"ERRORS (\d+)", o) or re.search(r"(NO KERNEL RUN|REFUSED)", o) or [None, "?"])[1])
          for t, _, o in results)))
    return worst


def fire_and_read(new: str, headlines: bool = False) -> int:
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
    for attempt in (1, 2, 3):
        r = subprocess.run([git_bash(), os.path.join(HERE, "om_fire.sh").replace("\\", "/"), os.path.basename(new)],
                           cwd=RUN, env=env, capture_output=True, text=True, encoding="utf-8", errors="replace",
                           timeout=900)
        if not script_race((r.stdout or "") + (r.stderr or "")):
            break
        # 12-23: om_fire.sh was being rewritten by another session mid-fire (bash read half a file: "syntax error
        # near unexpected token"). A half-written script is not a kernel verdict: wait for the write, fire again.
        print("SCRIPT RACE (try %d): om_fire.sh was mid-write; refiring in 15 s" % attempt, flush=True)
        time.sleep(15)
    fire_txt = os.path.join(RUN, "logs", stem_new + ".fire.txt")
    open(fire_txt, "w", encoding="utf-8").write((r.stdout or "") + (r.stderr or ""))
    logp = os.path.join(RUN, "logs", stem_new + ".log")
    if not os.path.exists(logp) or os.path.getmtime(logp) < t0:
        print("NO KERNEL RUN: %s was not written by this fire (rc %s). Fire output:" % (logp, r.returncode))
        print(((r.stdout or "") + (r.stderr or ""))[-1500:])
        return 3
    rd = read_log(stem_new)
    print("ERRORS %d  HOLES %d  WALL %ds: %s" % (len(rd["errors"]), len(rd["holes"]), round(time.time() - t0),
                                               " ".join(rd["holes"])))
    if headlines:
        for e in rd["errors"]:
            print("  ERR " + e[:170])
    else:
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
    ok.append(fire_targets(["--fire", "A.lean", "B.lean", "C.lean"]) == ["A.lean", "B.lean", "C.lean"])  # many shots
    ok.append(fire_targets(["--fire", "A.lean"]) == ["A.lean"])                     # one shot keeps the old path
    sp = {"replace": [{"old": "x", "new": "rcases le_or_lt 0 c", "count": 1}], "note": "N1"}
    d = derive_spec(sp, [("le_or_lt", "le_or_gt")], "N2")
    ok.append(d["replace"][0]["new"] == "rcases le_or_gt 0 c" and d["note"] == "N2" and sp["note"] == "N1")  # derive
    try:
        derive_spec(sp, [("absent_name", "x")])
        ok.append(False)
    except ValueError:
        ok.append(True)                                                              # negative: a dead sub refused
    ok.append(head_line("x\n" + HEAD + "  -- FF25A (idea 1)\nrest") == "  -- FF25A (idea 1)")  # head line, case kept
    ok.append(head_line("no head here") == "")                                          # negative: no head, no line
    ok.append(script_race("graph/om_fire.sh: line 60: syntax error near unexpected token `&'"))  # the 12-23 race
    ok.append(not script_race("ERRORS 4  HOLES 4"))                                      # negative: a real verdict
    print("selftest %d/%d" % (sum(ok), len(ok)))
    return 0 if all(ok) else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
