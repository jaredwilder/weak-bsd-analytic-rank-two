"""mk_spec47c.py - LC47c spec: LC47b repaired.

Kernel on LC47b_fullBSD_Q.lean:7284:4: "failed to synthesize instance of type class
OAI.NumberTheory.RankCircuits.XL.Reef.Ledge". XL.EC.completionExistence takes the library's scoped assembly
instances; the library's own closed form is RankCircuits.LT.modularity.completion (the one EllipticRank.upper uses,
EllipticRank.lean:10), already imported by the head through RankCircuits.LT.Coda. No new import.
usage: python -u LC/mk_spec47c.py [--force]
"""
import io
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mk_spec47 as m  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
BAD = "    OAI.NumberTheory.RankCircuits.XL.EC.completionExistence E inferInstance\n"
GOOD = "    OAI.NumberTheory.RankCircuits.LT.modularity.completion E inferInstance\n"


def main() -> int:
    if m.ALL.count(BAD) != 1:
        raise SystemExit("REFUSED: the line to repair is not there exactly once")
    par = io.open(os.path.join(HERE, "LCPar1.lean"), encoding="utf-8").read()
    par = "".join(l for l in par.splitlines(True) if not l.startswith("import ") and not l.startswith("#print"))
    spec = {"tag": "LC47c (cowboy ride volley 3, repair of LC47b; fire with: bash LC/lc_fire.sh --priv "
                   "LC47c_fullBSD_Q.lean): every elliptic curve over Q has a completed L-function whose root number "
                   "is (-1)^rank.",
            "edits": [{"old": m.A1, "new": par.strip("\n") + "\n\n" + m.A1},
                      {"old": m.A4, "new": m.PAR + m.ALL.replace(BAD, GOOD) + m.A4}]}
    out = os.path.join(HERE, "spec_LC47c.json")
    if os.path.exists(out) and "--force" not in sys.argv:
        raise SystemExit("REFUSED: %s exists (pass --force)" % out)
    json.dump(spec, io.open(out, "w", encoding="utf-8", newline="\n"), ensure_ascii=False, indent=1)
    print("WROTE", os.path.basename(out))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
