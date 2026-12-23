"""input_owners.py - for each named input a fullBSD_Q shot still cites (an 'Unknown identifier/constant' in its kernel
log), rank the shot's OWN kernel-checked theorems by word overlap, so an input is proved from what the proof already holds
before it is ever restated (12-23: canonicalHeight_smul_add_torsion was closed this way by canonicalHeight_add_torsion +
canonicalHeight_zsmul, already in the file).

MACHINE-GAP: python oracle/tools/lean_estate_find.py "heegner index" -> it searches the estate's Lean trees one name query
at a time (that query printed nothing); it cannot read a shot's kernel log, so it cannot pair every open input of the shot
with the shot's own declarations. This file does only that pairing; it reads a log + the shot and writes nothing.

usage: python graph/input_owners.py STEM [--top 4]      (reads STEM.lean and logs/STEM.log in the run dir)
       python graph/input_owners.py --selftest
"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
RUN = os.path.dirname(HERE)
UNK = re.compile(r"Unknown (?:identifier|constant) `([^`]+)`")
DECL = re.compile(r"^(?:theorem|lemma|def|noncomputable def|instance)\s+([A-Za-z_][\w.']*)", re.M)


def words(name: str) -> set:
    tail = name.split(".")[-1]
    return {w for w in re.split(r"[_.]", tail.lower()) if len(w) > 2}


def open_inputs(log: str) -> list:
    seen = []
    for n in UNK.findall(log):
        if n not in seen:
            seen.append(n)
    return seen


def rank(inputs: list, decls: list, top: int) -> dict:
    out = {}
    for n in inputs:
        w = words(n)
        scored = sorted(((len(w & words(d)), d) for d in decls), key=lambda t: (-t[0], t[1]))
        out[n] = [(s, d) for s, d in scored[:top] if s > 0]
    return out


def main(argv: list) -> int:
    if argv and argv[0] == "--selftest":
        return selftest()
    if not argv:
        print(__doc__)
        return 2
    stem = argv[0]
    top = int(argv[argv.index("--top") + 1]) if "--top" in argv else 4
    lean = open(os.path.join(RUN, stem + ".lean"), encoding="utf-8").read()
    log = open(os.path.join(RUN, "logs", stem + ".log"), encoding="utf-8", errors="replace").read()
    decls = DECL.findall(lean)
    inputs = open_inputs(log)
    print("INPUTS %d  OWN DECLS %d" % (len(inputs), len(decls)))
    for n, cands in rank(inputs, decls, top).items():
        print("%s\n    %s" % (n, "  |  ".join("%d %s" % c for c in cands) or "(no own theorem shares a word)"))
    return 0


def selftest() -> int:
    log = "x.lean:1:2: error(lean.unknownIdentifier): Unknown identifier `A.B.canonicalHeight_smul_add_torsion`\n" \
          "x.lean:3:4: error: Unknown constant `A.B.canonicalHeight_smul_add_torsion`"
    lean = "theorem canonicalHeight_add_torsion (P : X) : True := trivial\ntheorem period_pos_wc : True := trivial\n"
    ok = [open_inputs(log) == ["A.B.canonicalHeight_smul_add_torsion"]]                     # deduplicated
    r = rank(open_inputs(log), DECL.findall(lean), 3)["A.B.canonicalHeight_smul_add_torsion"]
    ok.append(bool(r) and r[0][1] == "canonicalHeight_add_torsion")                            # positive: the owner
    ok.append(all(d != "period_pos_wc" for _, d in r))                                         # negative: no overlap
    print("selftest %d/%d" % (sum(ok), len(ok)))
    return 0 if all(ok) else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
