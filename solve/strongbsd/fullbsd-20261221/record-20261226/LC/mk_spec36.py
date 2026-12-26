"""mk_spec36.py - LC36a spec (step 29, next shot): the Sha form of the one goal, with the rank-0 case worked.

LC35e left one goal: Sha = Re L^(r)(1) * torsion^2 / (r! * (period * regulator) * Tamagawa).
Here the rank is split inside that form. At rank 0 the regulator is PROVED to be 1 (the argument lifted verbatim from
LC27a), 0! = 1, and L(1) is the modular symbol of the curve's newform (period link), so the rank-0 goal reads
    Sha = Re {S}_f * torsion^2 / (period * Tamagawa).
usage: python -u LC/mk_spec36.py [--force]
"""
import io
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mk_spec33 as z  # noqa: E402
import mk_spec34 as g  # noqa: E402
import mk_spec35 as v  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
OLD_TAIL = "  refine ?LC_the_order_of_sha_is_the_normalized_real_derivative_times_torsion_squared_over_tamagawa\n"
LIFT = g.lift("    · have htop : Submodule.torsion", "      rw [hreg1, h0, iteratedDeriv_zero")
NEW_TAIL = (z.SPLIT + LIFT +
            "    rw [hreg1, h0, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, one_mul, mul_one]\n"
            "    obtain ⟨f, hf1, hfa, hLS⟩ := FullBSDQ.Formalizer.PeriodLink.period_link_of_curve (E : WeierstrassCurve ℚ)\n"
            "    rw [hLS L hLf]\n"
            "    refine ?LC_rank_zero_the_order_of_sha_is_the_real_modular_symbol_times_torsion_squared_over_period_times_tamagawa\n"
            "  · refine ?LC_positive_rank_the_order_of_sha_is_the_normalized_real_derivative_times_torsion_squared_over_tamagawa\n")


def main() -> int:
    body = v.BODY["e"]
    if body.count(OLD_TAIL) != 1:
        raise SystemExit("REFUSED: the LC35e body no longer ends with its one goal line")
    thm = (z.DOC + "theorem LC_leading_term_formula " + v.BINDERS + " :\n" + z.STMT + v.PRE +
           body.replace(OLD_TAIL, NEW_TAIL) + "\n")
    args = " htors hper hreg "
    call = "LC_leading_term_formula E L hLf" + args + "hR"
    edits = [{"from": z.PPART_FROM_ALL, "to": z.PPART_TO, "keep_to": True,
              "new": "    have hLCq : (0 : ℚ) < q := hRq ▸ hR\n"
                     "    exact LC_leading_term_formula E L hLf" + args + "hLCq\n\n"},
             {"old": z.j.S1_OLD, "new": z.s1(call)}, {"old": z.j.S2_OLD, "new": z.s2(call)},
             {"old": z.ANCHOR_THM, "new": thm + z.ANCHOR_THM}]
    tag = ("LC36a (step 29, next shot; fire with: bash LC/lc_fire.sh --priv LC36a_fullBSD_Q.lean): the Sha form of "
           "the one goal with the rank split inside it; at rank 0 the regulator is PROVED 1 and L(1) is the modular "
           "symbol, so the goal there is Sha = Re {S}_f * torsion^2 / (period * Tamagawa).")
    out = os.path.join(HERE, "spec_LC36a.json")
    if os.path.exists(out) and "--force" not in sys.argv:
        raise SystemExit("REFUSED: %s exists (pass --force)" % out)
    json.dump({"tag": tag, "edits": edits}, io.open(out, "w", encoding="utf-8", newline="\n"),
              ensure_ascii=False, indent=1)
    print("WROTE", os.path.basename(out), len(edits), "edits")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
