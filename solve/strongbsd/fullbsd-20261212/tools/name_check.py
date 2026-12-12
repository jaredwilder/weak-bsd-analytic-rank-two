"""name_check.py - resolve every dotted Lean name in a proof file BEFORE firing it.

12-11 /kbk process (BSD /solve): 38 of 114 fire reports this run carried an `Unknown constant` /
`Unknown identifier` error - a ~30 s box fire spent on a name that does not exist. This checks every
qualified name (A.b, A.B.c ...) the file mentions against the declarations in Mathlib, FormalConjectures
and our own modules on the box (plus the file's own declarations), in ONE ssh call, and prints the ones
with no declaration.

  python name_check.py FILE.lean [--from LINE]     names used from LINE on (default 1)
  python name_check.py --selftest                   offline checks of the extractor + the scope matcher
  python name_check.py --box-selftest               the same on the box's real Mathlib

A name A.B.c is KNOWN when some declaration's FULL name (namespace stack + declared name) ends in
`B.c` - the last two components, scoped. 12-11 /kbk process r1 (step 17): the old screen matched the
LAST component only, so `WeierstrassCurve.Affine.Point.smul_some` passed because an unrelated
`smul_some` exists elsewhere, and TB15_34 spent a whole fire on `Unknown constant`. Structure fields,
alias anonymous-constructor names and auto-generated suffixes (mk, ext_iff, ...) stay last-component
matches. This is a cheap screen, not the kernel.
"""
from __future__ import annotations

import pathlib
import re
import subprocess
import sys

SSH = ["ssh", "-i", str(pathlib.Path.home() / ".ssh/oracle_vast_ed25519"), "-o", "StrictHostKeyChecking=no",
       "-p", "32376", "root@ssh8.vast.ai"]
ROOTS = "/root/fc/.lake/packages/mathlib/Mathlib /root/fc/FormalConjectures /root/fc/FormalConjecturesForMathlib /root/fc/FullBSD"

# 12-11 /kbk process r1: lowercase namespace components after the head (Field.absoluteGaloisGroup.foo) -
# the old pattern stopped at `Field.absoluteGaloisGroup` (which exists) and passed the invented lemma
# under it; the kernel then named it Unknown constant at 902/906 on every TB11 fire.
NAME = re.compile(r"(?<![\w.])((?:[A-Z][\w']*\.)+(?:[\w']+\.)*[\w'₀-₉!?]+)")
SKIP_HEADS = {"E", "W", "L", "U", "F", "P", "Q", "G", "S", "N", "B"}  # local variables, not namespaces
# names Lean generates without a source line: last-component match is the honest screen for these
AUTOGEN = {"mk", "rec", "recOn", "casesOn", "noConfusion", "ext", "ext_iff", "injEq", "inj", "eq_def",
           "induct", "sizeOf_spec", "brecOn", "below"}


def names_in(src: str, start: int = 1) -> list[str]:
    out: set[str] = set()
    for i, ln in enumerate(src.splitlines(), 1):
        if i < start:
            continue
        code = ln.split("--", 1)[0]
        for m in NAME.finditer(code):
            n = m.group(1)
            if n.split(".")[0] in SKIP_HEADS:
                continue
            out.add(n)
    return sorted(out)


# one scanner, run on the box over every root AND locally over the file's own declarations
SCAN = r'''
import re
_decl = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|nonrec|partial|unsafe)\s+)*"
                   r"(?:theorem|lemma|def|abbrev|instance|structure|class|inductive|alias|opaque|axiom)\s+([^\s(:{\[]+)")
_field = re.compile(r"^\s+([^\s:(]+)\s*:")
_ns = re.compile(r"^\s*namespace\s+(\S+)")
_sec = re.compile(r"^\s*(?:noncomputable\s+)?(?:section|mutual)\b")
_end = re.compile(r"^\s*end\b")

def scan(txt, want_lasts, pairs, lasts, lenient):
    stack = []
    for ln in txt.splitlines():
        m = _ns.match(ln)
        if m:
            stack.append(m.group(1).split("."))
            continue
        if _sec.match(ln):
            stack.append([])
            continue
        if _end.match(ln):
            if stack:
                stack.pop()
            continue
        m = _decl.match(ln)
        if m:
            nm = m.group(1)
            if nm.startswith("⟨"):
                for part in re.split(r"[⟨⟩,\s]+", ln.split(nm[0], 1)[1].split("⟩")[0]):
                    if part:
                        lenient.add(part.split(".")[-1])
                continue
            if nm.startswith("_root_."):
                full = nm[len("_root_."):].split(".")
            else:
                full = [c for seg in stack for c in seg] + nm.split(".")
            last = full[-1]
            if last in want_lasts:
                lasts.add(last)
                if len(full) >= 2:
                    pairs.add(full[-2] + "." + last)
            continue
        m = _field.match(ln)
        if m and m.group(1).split(".")[-1] in want_lasts:
            lenient.add(m.group(1).split(".")[-1])
'''

REMOTE = SCAN + r'''
import glob, json, os, sys
want = set(json.loads(sys.stdin.readline()))
# 12-11 /kbk process: core Lean (Init/Std/Lean) lives in the toolchain, not Mathlib - without it the gate
# refused Nat.eq_one_of_mul_eq_one_right, which the kernel then accepted (one fire round lost).
roots = %s + sorted(glob.glob("/root/.elan/toolchains/*/src/lean"))
pairs, lasts, lenient = set(), set(), set()
for root in roots:
    for dp, _, fs in os.walk(root):
        for f in fs:
            if not f.endswith(".lean"):
                continue
            try:
                txt = open(os.path.join(dp, f), encoding="utf-8").read()
            except Exception:
                continue
            scan(txt, want, pairs, lasts, lenient)
print(json.dumps({"pairs": sorted(pairs), "lasts": sorted(lasts), "lenient": sorted(lenient)}))
''' % repr(ROOTS.split())


def known(n: str, pairs: set[str], lasts: set[str], lenient: set[str]) -> bool:
    """A.B.c is known when a declaration's full name ends in B.c; fields / alias parts / autogen by last."""
    parts = n.split(".")
    last = parts[-1]
    if last in lenient or (last in AUTOGEN and last in lasts):
        return True
    if len(parts) >= 3 and parts[-2] in AUTOGEN:  # Foo.mk.injEq style
        return True
    return (parts[-2] + "." + last) in pairs if len(parts) >= 2 else last in lasts


def local_decls(srcs: list[str], want: set[str]) -> tuple[set[str], set[str], set[str]]:
    env: dict = {}
    exec(SCAN, env)
    pairs, lasts, lenient = set(), set(), set()
    for s in srcs:
        env["scan"](s, want, pairs, lasts, lenient)
    return pairs, lasts, lenient


def check_on_box(names: list[str], local_srcs: list[str] | None = None) -> dict[str, bool]:
    """Ship a python walker over stdin: no shell quoting, so primes and unicode names survive."""
    import json
    lasts_want = sorted({n.split(".")[-1] for n in names})
    payload = json.dumps(lasts_want) + "\n"
    res = subprocess.run(SSH + ["python3 -c " + repr_shell(REMOTE)], input=payload, capture_output=True,
                         text=True, encoding="utf-8", timeout=300)
    line = [x for x in res.stdout.splitlines() if x.startswith("{")]
    got = json.loads(line[-1]) if line else {"pairs": [], "lasts": [], "lenient": []}
    pairs, lasts, lenient = set(got["pairs"]), set(got["lasts"]), set(got["lenient"])
    lp, ll, le = local_decls(local_srcs or [], set(lasts_want))
    pairs |= lp
    lasts |= ll
    lenient |= le
    return {n: known(n, pairs, lasts, lenient) for n in names}


def repr_shell(code: str) -> str:
    """single-quote a script for the remote shell (escape embedded single quotes)."""
    return "'" + code.replace("'", "'\"'\"'") + "'"


def selftest() -> int:
    src = ("theorem t := by\n  exact Ideal.map_eq_of_inertia_le (E.galoisRepresentation.ρ a)\n"
           "  -- Comment.Name should be ignored\n  rw [Nat.card_coe_set_eq, mul_comm]\n")
    got = names_in(src)
    lib = ("namespace WeierstrassCurve.Affine\nnamespace Point\ntheorem smul_eq (x : X) : x = x := rfl\n"
           "end Point\nend WeierstrassCurve.Affine\n"
           "namespace Finset\ntheorem smul_some : True := trivial\nend Finset\n"
           "structure Foo where\n  bar_field : Nat\n"
           "noncomputable section\nnamespace PR41197.WeierstrassCurve\n"
           "theorem zsmul_eq_smulEval : True := trivial\nend PR41197.WeierstrassCurve\nend\n")
    want = {"smul_eq", "smul_some", "bar_field", "zsmul_eq_smulEval", "ext_iff"}
    pairs, lasts, lenient = local_decls([lib], want)
    checks = [
        ("Ideal.map_eq_of_inertia_le" in got, "dotted theorem name extracted"),
        ("Nat.card_coe_set_eq" in got, "name inside rw [...] extracted"),
        (not any(n.startswith("E.") for n in got), "local-variable projections skipped"),
        ("Field.absoluteGaloisGroup.exists_map_restrictNormal_eq_of_mem_inertia"
         in names_in("  exact Field.absoluteGaloisGroup.exists_map_restrictNormal_eq_of_mem_inertia vℓ Q σ.2\n"),
         "lowercase middle namespace kept whole (missed at TB11 902/906)"),
        (not any("Comment" in n for n in got), "names in comments skipped"),
        (names_in(src, start=4) == ["Nat.card_coe_set_eq"], "--from LINE restricts to later lines"),
        (not known("WeierstrassCurve.Affine.Point.smul_some", pairs, lasts, lenient),
         "POSITIVE CONTROL: Point.smul_some refused though Finset.smul_some exists (TB15_34 miss)"),
        (known("WeierstrassCurve.Affine.Point.smul_eq", pairs, lasts, lenient), "scoped real name passes"),
        (known("Finset.smul_some", pairs, lasts, lenient), "the real smul_some passes under its own namespace"),
        (known("Foo.bar_field", pairs, lasts, lenient), "structure field passes"),
        (known("PR41197.WeierstrassCurve.zsmul_eq_smulEval", pairs, lasts, lenient),
         "in-file namespace inside a noncomputable section passes"),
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
    if argv[0] == "--box-selftest":
        v = check_on_box(["Nat.eq_one_of_mul_eq_one_right", "Nat.card_coe_set_eq", "Foo.no_such_name_zz9",
                          "WeierstrassCurve.Affine.Point.smul_some", "WeierstrassCurve.Affine.Point.add_some"])
        checks = [(v["Nat.eq_one_of_mul_eq_one_right"], "core-Lean name found (toolchain src)"),
                  (v["Nat.card_coe_set_eq"], "Mathlib name found"),
                  (not v["Foo.no_such_name_zz9"], "absent name flagged"),
                  (not v["WeierstrassCurve.Affine.Point.smul_some"], "Point.smul_some flagged (TB15_34 miss)"),
                  (v["WeierstrassCurve.Affine.Point.add_some"], "Point.add_some found")]
        for p, w in checks:
            print(("PASS " if p else "FAIL ") + w)
        print(f"BOX_SELFTEST {sum(p for p, _ in checks)}/{len(checks)}")
        return 0 if all(p for p, _ in checks) else 1
    path = pathlib.Path(argv[0])
    start = int(argv[argv.index("--from") + 1]) if "--from" in argv else 1
    src = path.read_text(encoding="utf-8")
    names = names_in(src, start)
    verdict = check_on_box(names, [src])
    missing = [n for n, ok in verdict.items() if not ok]
    print(f"NAMES_CHECKED {len(names)}  MISSING {len(missing)}")
    for n in missing:
        print(f"  MISSING {n}")
    return 1 if missing else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
