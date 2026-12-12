"""fire_full.py - one call: fire a Lean file at the BSD box kernel and read the WHOLE truth.

Replaces the hand-typed scp + ssh + lake + grep line (typed ~90 times on 12-11) and closes the
silent-hole gap: a named hole `?x` elaborated inside a nested have/obtain can vanish from the
kernel's error list (HoleProbe 12-04, seen again 12-11 three times). This tool reads the source,
lists every named hole, and marks each one REPORTED (kernel printed `case x`) or SILENT.

Usage:
  python fire_full.py FILE.lean [--log OUT.log] [--olean]   fire, print errors + hole census
  python fire_full.py --selftest                              offline census check (no box)
Exit code: 0 = CLEAN (no errors, no holes), 1 = open work, 2 = fire failed.
"""
from __future__ import annotations

import pathlib
import re
import subprocess
import sys
import time

HOST = "root@ssh8.vast.ai"
PORT = "32376"
KEY = str(pathlib.Path.home() / ".ssh" / "oracle_vast_ed25519")
REMOTE_DIR = "/root/fc/FullBSD"

HOLE_RE = re.compile(r"(?::=|\bexact)\s*\?([A-Za-z][A-Za-z0-9_']*)")  # term-position holes (`:= ?x`, `exact ?x`): the silent-risk kind
CASE_RE = re.compile(r"^case\s+([A-Za-z][A-Za-z0-9_'.]*)", re.M)
ERR_RE = re.compile(r"^\S+\.lean:\d+:\d+: error[^\n]*", re.M)
AX_RE = re.compile(r"^'[^']+' depends on axioms: \[[^\]]*\]", re.M)


def source_holes(text: str) -> list[str]:
    """Named holes in the source, comments stripped, `?_` excluded, first-seen order."""
    body = re.sub(r"--[^\n]*", "", text)
    body = re.sub(r"/-.*?-/", "", body, flags=re.S)
    seen: list[str] = []
    for m in HOLE_RE.finditer(body):
        name = m.group(1)
        if name not in seen:
            seen.append(name)
    return seen


def census(src: str, log: str) -> dict:
    holes = source_holes(src)
    cases = set(CASE_RE.findall(log))
    reported = [h for h in holes if h in cases or any(c.endswith("." + h) for c in cases)]
    silent = [h for h in holes if h not in reported]
    return {
        "errors": ERR_RE.findall(log),
        "holes": holes,
        "reported": reported,
        "silent": silent,
        "axioms": AX_RE.findall(log),
    }


def fire(path: pathlib.Path, olean: bool) -> tuple[str, float]:
    name = path.name
    t0 = time.time()
    subprocess.run(["scp", "-q", "-i", KEY, "-P", PORT, str(path), f"{HOST}:{REMOTE_DIR}/"],
                   check=True)
    build = f"lean -o {name[:-5]}.olean {name}" if olean else f"lean {name}"
    remote = (f"cd /root/fc && sed -i 's/\\r$//' FullBSD/{name} && export PATH=/root/.elan/bin:$PATH && "
              f"lake env bash -c 'cd FullBSD && export LEAN_PATH=$LEAN_PATH:{REMOTE_DIR}; timeout 500 {build}'")
    r = subprocess.run(["ssh", "-i", KEY, "-p", PORT, HOST, remote], capture_output=True,
                       text=True, encoding="utf-8", errors="replace")
    return (r.stdout or "") + (r.stderr or ""), time.time() - t0


def report(c: dict, secs: float | None) -> int:
    if secs is not None:
        print(f"FIRE_SECONDS {secs:.1f}")
    print(f"KERNEL_ERRORS {len(c['errors'])}")
    for e in c["errors"]:
        print("  " + e)
    print(f"NAMED_HOLES {len(c['holes'])}  reported={len(c['reported'])}  silent={len(c['silent'])}")
    for h in c["reported"]:
        print(f"  REPORTED ?{h}")
    for h in c["silent"]:
        print(f"  SILENT   ?{h}")
    bad_ax = [a for a in c["axioms"] if "sorryAx" in a]
    print(f"AXIOM_LINES {len(c['axioms'])}  with_sorryAx={len(bad_ax)}")
    for a in bad_ax:
        print("  " + a)
    clean = not c["errors"] and not c["holes"] and not bad_ax
    print("VERDICT CLEAN" if clean else "VERDICT OPEN")
    return 0 if clean else 1


def proof_key(src: str) -> str:
    """Content of a proof with `--` comments and blank lines removed: two files with the same key
    are the same shot (12-11 step 24: TH2 fired identical to FROZEN3 after a silent sed miss)."""
    import hashlib
    lines = []
    for ln in src.splitlines():
        code = ln.split("--", 1)[0].rstrip()
        if code.strip():
            lines.append(code)
    return hashlib.sha256("\n".join(lines).encode("utf-8")).hexdigest()


def dupes(srcs) -> list[tuple[str, str]]:
    """srcs: dict or list of (file, source); the same file named twice is a duplicate too."""
    seen: dict[str, str] = {}
    out = []
    for f, s in (srcs.items() if isinstance(srcs, dict) else srcs):
        k = proof_key(s)
        if k in seen:
            out.append((f, seen[k]))
        else:
            seen[k] = f
    return out


def error_detail(log: str, n: int = 6) -> list[str]:
    """Each `error` line with its next n lines (the expected/actual types), so one fire is enough."""
    """12-12 /kbk process: the first n lines of an `unsolved goals` block are hypotheses, so the GOAL
    (the `⊢` line the next shot needs) was cut off and cost a second fire. Now every `⊢` line of the
    block and its 4 continuation lines are carried too."""
    out, lines = [], log.splitlines()
    for i, ln in enumerate(lines):
        if ": error" in ln:
            out.append(ln)
            j = i + 1
            while j < len(lines) and ": error" not in lines[j] and not lines[j].startswith("====="):
                j += 1
            block = lines[i + 1:j]
            keep = set(range(min(n, len(block))))
            for k, x in enumerate(block):
                if "⊢" in x:
                    keep.update(range(k, min(k + 5, len(block))))
            out.extend("      " + block[k] for k in sorted(keep))
    return out


CORE_OK = {"Int.natAbs_ne_zero", "Nat.le_mul_of_pos_right", "Nat.eq_one_of_dvd_one", "NumberField.hermiteTheorem"}


def names_gate(files: list[str], start: int) -> set[str]:
    """Run name_check over each file's distinct names in ONE ssh call; return the files to refuse."""
    import name_check
    srcs = {f: pathlib.Path(f).read_text(encoding="utf-8") for f in files}
    per_file = {f: set(name_check.names_in(s, start)) for f, s in srcs.items()}
    allnames = sorted(set().union(*per_file.values()))
    verdict = name_check.check_on_box(allnames, list(srcs.values()))
    return refusals(per_file, verdict, ALLOW)


ALLOW: set[str] = set()


def refusals(per_file: dict, verdict: dict, allow: set[str]) -> set[str]:
    """12-11 /kbk process: a missing name in EVERY file is the shared base's KNOWN HOLE (the math gap the
    kernel will name), not an invention - print it and fire anyway. Only a name a variant ADDED is refused.
    Before: the shared hole factorization_absNorm_derivative_le refused all 4 TB11 files (whole fire lost)."""
    missing = {f: {n for n in ns if not verdict.get(n, True) and n not in CORE_OK and n not in allow}
               for f, ns in per_file.items()}
    shared = set.intersection(*missing.values()) if len(missing) > 1 else set()
    for n in sorted(shared):
        print(f"NAMES_KNOWN_HOLE {n} (in every file: the kernel names it, fired anyway)")
    refused = set()
    for f, bad in missing.items():
        bad = sorted(bad - shared)
        if bad:
            refused.add(f)
            print(f"NAMES_REFUSED {f}: {', '.join(bad)}")
    return refused


def selftest() -> int:
    src = ("theorem t : P := by\n  -- ?commented_out\n  have a : A := ?shown\n"
           "  obtain ⟨x⟩ : B := ?hidden\n  exact ?_\n")
    log = "F.lean:3:4: error: unsolved goals\ncase shown\n⊢ A\n"
    c = census(src, log)
    checks = [
        (c["holes"] == ["shown", "hidden"], "holes found, comment and ?_ ignored"),
        (c["reported"] == ["shown"], "kernel-printed case is REPORTED"),
        (c["silent"] == ["hidden"], "missing case is SILENT"),
        (len(c["errors"]) == 1, "error line parsed"),
        (census("theorem t : P := trivial\n", "")["holes"] == [], "clean file has no holes"),
        (census("theorem t : P := by\n  have h : Q := by\n    exact ?deep\n  exact h\n", "")["silent"] == ["deep"],
         "`exact ?x` holes are censused too (missed on 12-11 f3_8)"),
        (census("example : A ∧ B := by\n  refine ⟨?a, ?b⟩\n  · exact x\n", "")["holes"] == [],
         "refine labels are not term holes (the kernel reports unsolved refine goals itself)"),
        (dupes({"A.lean": "theorem t := by\n  simp\n", "B.lean": "theorem t := by -- route B\n  simp\n\n"})
         == [("B.lean", "A.lean")], "comment-only variant is refused as a duplicate shot"),
        (dupes({"A.lean": "theorem t := by\n  simp\n", "B.lean": "theorem t := by\n  ring\n"}) == [],
         "a real variant passes the duplicate check"),
        (dupes([("A.lean", "x"), ("A.lean", "x")]) == [("A.lean", "A.lean")],
         "the same file named twice is refused (the dict version let it fire, 12-11 control)"),
        (len(error_detail("F:1:1: error: Type mismatch\n  h\nhas type\n  A\nF:2:1: error: x\n")) == 5,
         "error detail carries the type lines under each error"),
        (any("⊢ GOAL" in x for x in error_detail("F:1:1: error: unsolved goals\n" + "h : T\n" * 12 + "⊢ GOAL\n")),
         "the ⊢ goal survives a long hypothesis list (12-12: it was cut, cost a refire)"),
        (refusals({"A": {"h", "ok"}, "B": {"h", "ok"}}, {"h": False, "ok": True}, set()) == set(),
         "a missing name shared by every file is a known hole, not a refusal (TB11 fire was lost to it)"),
        (refusals({"A": {"h", "bad"}, "B": {"h"}}, {"h": False, "bad": False}, set()) == {"A"},
         "a missing name only one variant added is still refused"),
        (refusals({"A": {"bad"}}, {"bad": False}, set()) == {"A"},
         "a lone file's missing name is still refused"),
        (refusals({"A": {"bad"}}, {"bad": False}, {"bad"}) == set(), "--allow NAME lets a named hole fire"),
    ]
    ok = 0
    for passed, what in checks:
        print(("PASS " if passed else "FAIL ") + what)
        ok += passed
    print(f"SELFTEST {ok}/{len(checks)}")
    return 0 if ok == len(checks) else 1


def main(argv: list[str]) -> int:
    if not argv or argv[0] in ("-h", "--help"):
        print(__doc__)
        return 0
    if argv[0] == "--selftest":
        return selftest()
    files = [a for a in argv if a.endswith(".lean")]
    for i, a in enumerate(argv):
        if a == "--allow" and i + 1 < len(argv):
            ALLOW.add(argv[i + 1])
    if "--names" in argv:
        # 12-11 step 8: 3 of 8 routes in step 7 fired invented lemma names; refuse those files BEFORE the box
        refused = names_gate(files, int(argv[argv.index("--names") + 1]) if argv.index("--names") + 1 < len(argv)
                             and argv[argv.index("--names") + 1].isdigit() else 1)
        files = [f for f in files if f not in refused]
        if not files:
            print("REFUSED: every file uses a name that does not exist")
            return 2
    if len(files) > 1:
        # K-wide: every candidate whole proof fired in parallel, one wall clock for all (12-11 kbk process)
        import concurrent.futures as cf
        dd = dupes([(f, pathlib.Path(f).read_text(encoding="utf-8")) for f in files])
        if dd:
            for f, same in dd:
                print(f"DUPLICATE_SHOT {f} == {same} (code identical once comments are removed)")
            print("REFUSED: every route file must differ in code from the others")
            return 2
        t0 = time.time()
        with cf.ThreadPoolExecutor(max_workers=len(files)) as ex:
            futs = {f: ex.submit(fire, pathlib.Path(f), False) for f in files}
        best = None
        for f in files:
            log, secs = futs[f].result()
            p = pathlib.Path(f)
            p.with_suffix(".fire.log").write_text(log, encoding="utf-8")
            print(f"===== {f}")
            c = census(p.read_text(encoding="utf-8"), log)
            report(c, secs)
            if "--detail" in argv:
                print("\n".join(error_detail(log)[:200]))
            score = (len(c["errors"]), len(c["holes"]))
            best = min(best, (score, f)) if best else (score, f)
        print(f"K_WIDE {len(files)} files in {time.time() - t0:.1f} s; PICK {best[1]} errors={best[0][0]} holes={best[0][1]}")
        return 0
    path = pathlib.Path(argv[0])
    log_path = pathlib.Path(argv[argv.index("--log") + 1]) if "--log" in argv else path.with_suffix(".fire.log")
    try:
        log, secs = fire(path, "--olean" in argv)
    except subprocess.CalledProcessError as e:
        print(f"FIRE_FAILED {e}")
        return 2
    log_path.write_text(log, encoding="utf-8")
    print(f"LOG {log_path}")
    return report(census(path.read_text(encoding="utf-8"), log), secs)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
