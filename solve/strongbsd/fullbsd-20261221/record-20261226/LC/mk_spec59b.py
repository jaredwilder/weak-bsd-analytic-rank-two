"""mk_spec59b.py - LC59b spec: LC59a repaired.

Kernel on LC59a_fullBSD_Q.lean:8236:55: "unsolved goals ⊢ Complex.re ?m.252 < 2" (and 8236:74, 8212:110): the point
s of Mathlib's mellin_hasDerivAt_of_isBigO_rpow was left as a metavariable. It is named here (s := 1).
usage: python -u LC/mk_spec59b.py [--force]
"""
import io
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mk_spec59 as m  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
BAD = "  have h := (mellin_hasDerivAt_of_isBigO_rpow hi htop (by norm_num) hbot (by norm_num)).2\n"
GOOD = ("  have h := (mellin_hasDerivAt_of_isBigO_rpow (s := (1 : ℂ)) hi htop (by norm_num) hbot "
        "(by norm_num)).2\n")


def main() -> int:
    if m.THM.count(BAD) != 1:
        raise SystemExit("REFUSED: the line to repair is not there exactly once")
    spec = {"tag": "LC59b (cowboy ride volley 16, repair of LC59a; fire with: bash LC/lc_fire.sh --priv "
                   "LC59b_fullBSD_Q.lean): for a curve with L(E,1) = 0, sqrt N/(2 pi) * L'(E,1) = integral of "
                   "log x * f(i x/sqrt N) over x > 0.",
            "edits": [{"old": m.A4, "new": m.THM.replace(BAD, GOOD) + m.A4}]}
    out = os.path.join(HERE, "spec_LC59b.json")
    if os.path.exists(out) and "--force" not in sys.argv:
        raise SystemExit("REFUSED: %s exists (pass --force)" % out)
    json.dump(spec, io.open(out, "w", encoding="utf-8", newline="\n"), ensure_ascii=False, indent=1)
    print("WROTE", os.path.basename(out))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
