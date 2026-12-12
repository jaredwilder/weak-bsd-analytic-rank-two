"""fire_round.py - one call per solve round: fire N whole-proof files K-wide and print the SOLVE LAW lines.

Born 12-12 (/kbk process round 1): every step of the fullBSD solve re-typed the same fire_full.py command
(5 --allow names, --names 52, --detail), then a grep, then hand-composed `TESTED k: file -> verdict` and
`KERNEL: <first error>` lines. Measured: K-wide costs ~3 s per extra file (67 s for 2, 71 s for 3), so
width is nearly free and the hand loop was the loss. This tool does the fire, the grep and the report lines.

Usage:
  python fire_round.py F1.lean F2.lean ... [--out X.out]    fire all, print TESTED/KERNEL lines
  python fire_round.py --parse X.out                         re-print the lines from a saved fire output
  python fire_round.py --selftest                            offline parser check (no box)
"""
from __future__ import annotations

import os
import pathlib
import re
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
ALLOWS = ["Field.absoluteGaloisGroup.exists_conj_local_inertia_mul", "Ring.toIntAlgebra",
          "MulSemiringAction.toRingHom_apply", "Ideal.LiesOver.over", "AlgEquiv.restrictNormal_commutes"]
SECTION_RE = re.compile(r"^===== (\S+)$", re.M)
ERR_RE = re.compile(r"^\s*(\S+\.lean:\d+:\d+: error(?:\([^)\n]*\))?:[^\n]*)", re.M)  # `error(lean.unknownIdentifier):` too (s25a)
COUNT_RE = re.compile(r"^KERNEL_ERRORS (\d+)$", re.M)
HOLES_RE = re.compile(r"^NAMED_HOLES (\d+)", re.M)
VERD_RE = re.compile(r"^VERDICT (\w+)$", re.M)


def parse(out: str) -> list[dict]:
    """One row per fired file: errors, holes, verdict, first error line (verbatim)."""
    rows = []
    marks = list(SECTION_RE.finditer(out))
    for i, m in enumerate(marks):
        body = out[m.end(): marks[i + 1].start() if i + 1 < len(marks) else len(out)]
        body = body.split("\nK_WIDE ", 1)[0]
        ec, hc, vd = COUNT_RE.search(body), HOLES_RE.search(body), VERD_RE.search(body)
        first = ERR_RE.search(body)
        rows.append({"file": m.group(1), "errors": int(ec.group(1)) if ec else -1,
                     "holes": int(hc.group(1)) if hc else -1, "verdict": vd.group(1) if vd else "NO_FIRE",
                     "first": first.group(1).strip() if first else ""})
    for ln in out.splitlines():  # files the names gate refused never reach the box: still a verdict
        if ln.startswith("NAMES_REFUSED "):
            f, why = ln[len("NAMES_REFUSED "):].split(":", 1)
            rows.append({"file": f.strip(), "errors": -1, "holes": -1, "verdict": "REFUSED_NAMES",
                         "first": "invented names:" + why})
    return rows


def lines(rows: list[dict]) -> list[str]:
    out = []
    for k, r in enumerate(rows, 1):
        if r["verdict"] == "CLEAN":
            v = "CLEAN (0 errors, 0 holes)"
        elif r["verdict"] == "REFUSED_NAMES":
            v = "REFUSED " + r["first"]
        else:
            v = f"{r['verdict']} errors={r['errors']} holes={r['holes']}"
        out.append(f"TESTED {k}: {r['file']} -> {v}")
    for r in rows:
        if r["first"] and r["verdict"] != "REFUSED_NAMES":
            out.append(f"KERNEL: {r['first']}")
    fired = [r for r in rows if r["errors"] >= 0]
    if fired:
        b = min(fired, key=lambda r: (r["errors"], r["holes"]))
        out.append(f"BEST {b['file']} errors={b['errors']} holes={b['holes']}")
    return out


def fire(files: list[str], out_path: pathlib.Path) -> str:
    cmd = [sys.executable, str(HERE / "fire_full.py"), *files, "--names", "52", "--detail"]
    for a in ALLOWS:
        cmd += ["--allow", a]
    env = dict(os.environ, PYTHONUTF8="1", PYTHONUNBUFFERED="1")
    r = subprocess.run(cmd, cwd=HERE, capture_output=True, text=True, encoding="utf-8", errors="replace",
                       env=env, timeout=590)
    text = (r.stdout or "") + (r.stderr or "")
    out_path.write_text(text, encoding="utf-8")
    return text


def selftest() -> int:
    sample = ("NAMES_REFUSED TB_C.lean: Foo.bar\n===== TB_A.lean\nFIRE_SECONDS 66.0\nKERNEL_ERRORS 2\n"
              "  TB_A.lean:50:10: error: unsolved goals\n  TB_A.lean:50:99: error: Type mismatch\n"
              "NAMED_HOLES 4  reported=4  silent=0\nAXIOM_LINES 0  with_sorryAx=0\nVERDICT OPEN\n"
              "TB_A.lean:50:10: error: unsolved goals\n===== TB_B.lean\nFIRE_SECONDS 67.0\nKERNEL_ERRORS 0\n"
              "NAMED_HOLES 0  reported=0  silent=0\nAXIOM_LINES 1  with_sorryAx=0\nVERDICT CLEAN\n"
              "K_WIDE 2 files in 68.0 s; PICK TB_B.lean errors=0 holes=0\n")
    rows = parse(sample)
    ls = lines(rows)
    checks = [
        (len(rows) == 3, "one row per fired file plus the names-refused file"),
        (rows[0]["first"] == "TB_A.lean:50:10: error: unsolved goals", "first error kept verbatim"),
        (rows[1]["verdict"] == "CLEAN" and rows[1]["errors"] == 0, "CLEAN file read as CLEAN"),
        ("TESTED 1: TB_A.lean -> OPEN errors=2 holes=4" in ls, "TESTED line for an open file"),
        ("TESTED 2: TB_B.lean -> CLEAN (0 errors, 0 holes)" in ls, "TESTED line for a clean file"),
        (any(x.startswith("TESTED 3: TB_C.lean -> REFUSED") for x in ls), "refused file still gets a TESTED line"),
        ("KERNEL: TB_A.lean:50:10: error: unsolved goals" in ls, "KERNEL line verbatim"),
        ("BEST TB_B.lean errors=0 holes=0" in ls, "best pick"),
        (parse("") == [], "empty output -> no rows"),
        (parse("===== F.lean\nKERNEL_ERRORS 2\n  F.lean:50:2412: error(lean.unknownIdentifier): Unknown constant `X`\n"
               "  F.lean:871:65: error: unsolved goals\nVERDICT OPEN\n")[0]["first"].startswith("F.lean:50:2412"),
         "a tagged error(lean.x): line is the first error (s25a picked 871 instead)"),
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
    if argv[0] == "--parse":
        text = pathlib.Path(argv[1]).read_text(encoding="utf-8", errors="replace")
    else:
        files = [a for a in argv if a.endswith(".lean")]
        out_path = HERE / (argv[argv.index("--out") + 1] if "--out" in argv else "round.out")
        text = fire(files, out_path)
        print(f"OUT {out_path.name}")
    for ln in lines(parse(text)):
        print(ln)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
