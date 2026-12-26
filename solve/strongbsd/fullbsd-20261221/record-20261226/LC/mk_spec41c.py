"""mk_spec41c.py - LC41c spec: LC41b with the last line of the rational denominator bound repaired.

Kernel on LC41b_fullBSD_Q.lean:4715:4: "Type mismatch: Rat.den_dvd n ?m has type ↑(Rat.divInt n ?m).den ∣ ?m but is
expected to have type ↑(↑n / ↑(...)).den ∣ ...". Mathlib states den_dvd for Rat.divInt; the quotient is rewritten to
that form first (Rat.divInt_eq_div).      usage: python -u LC/mk_spec41c.py [--force]
"""
import io
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mk_spec41 as m  # noqa: E402
import mk_spec41b as b  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
BAD = "    rw [ht]\n    exact Rat.den_dvd n _\n"
GOOD = "    rw [ht, ← Rat.divInt_eq_div]\n    exact Rat.den_dvd n _\n"


def main() -> int:
    if m.DEN.count(BAD) != 1:
        raise SystemExit("REFUSED: the line to repair is not there exactly once")
    tag = ("LC41c (repair of LC41b; fire with: bash LC/lc_fire.sh --priv LC41c_fullBSD_Q.lean): the rational "
           "denominator bound, cusp symbols and the Mazur-Tate element.")
    out = os.path.join(HERE, "spec_LC41c.json")
    if os.path.exists(out) and "--force" not in sys.argv:
        raise SystemExit("REFUSED: %s exists (pass --force)" % out)
    json.dump({"tag": tag, "edits": [{"old": m.A1, "new": b.CUSP + m.A1},
                                     {"old": m.A2, "new": m.DEN.replace(BAD, GOOD) + m.A2}]},
              io.open(out, "w", encoding="utf-8", newline="\n"), ensure_ascii=False, indent=1)
    print("WROTE", os.path.basename(out))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
