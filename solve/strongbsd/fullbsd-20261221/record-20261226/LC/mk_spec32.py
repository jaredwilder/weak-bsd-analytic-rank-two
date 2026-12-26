"""mk_spec32.py - LC32a/b/c specs (step 26): a goal the theorem's own hypotheses settle is CLOSED.

LC31a left two goals at rank 1 in the first theorem: the real part and the imaginary part of L'(1) = q * period * reg.
The theorem is handed `hcim : (meromorphicTrailingCoeffAt L 1).im = 0`, and at rank 1 the trailing coefficient IS
the derivative (htr1). So the imaginary-part goal is proved here, in all three files. The real-part goal then takes
three forms:
  LC32a  as it stands
  LC32b  rewritten on the trailing coefficient, the very quantity of the rank 2+ goal (one statement, every rank >= 1)
  LC32c  with the right side reduced to real numbers (no complex casts left)
Rank 0 carries the prime-power form of the divisibility (LC30e) and the two-sided count; S4, S5 as in LC31a.
usage: python -u LC/mk_spec32.py [--force]
"""
import io
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mk_spec29 as j  # noqa: E402
import mk_spec30 as k  # noqa: E402
import mk_spec30r as r  # noqa: E402
import mk_spec31 as m  # noqa: E402

REIM = ("Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.ratCast_re, "
        "Complex.ratCast_im, mul_zero, zero_mul, sub_zero, add_zero")
S1_HEAD = ("            field_simp [hnC']\n          refine ⟨" + j.QEXPR + ", ?_⟩\n"
           "          have hLCd : deriv L 1 = meromorphicTrailingCoeffAt L (1 : ℂ) := by\n"
           "            rw [htr1, iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one]\n"
           "          refine Complex.ext ?_ (by rw [hLCd, hcim]; first | (simp only [" + REIM + "]; done) | simp [Complex.mul_im])\n")
S1 = {
    "a": S1_HEAD + "          refine ?Q1_rank_one_real_part_of_the_derivative_is_the_real_part_of_arithmetic_number_times_period_times_regulator\n        exact hval",
    "b": S1_HEAD + "          rw [hLCd]\n          refine ?Q1_rank_one_real_part_of_the_trailing_coefficient_is_the_real_part_of_arithmetic_number_times_period_times_regulator\n        exact hval",
    "c": S1_HEAD + "          simp only [" + REIM + "]\n          refine ?Q1_rank_one_real_part_of_the_derivative_is_arithmetic_number_times_period_times_regulator_in_real_numbers\n        exact hval",
}
S3_PP = k.s3("b").replace(r.BAD, r.GOOD).replace(k.COUNT_OLD, k.COUNT_TWO)
WORDS = {
    "a": "rank 1: the imaginary part of L'(1) is PROVED zero from the theorem's own hypothesis on the trailing coefficient; the real part stands as it was",
    "b": "rank 1: imaginary part PROVED; the real part rewritten on the trailing coefficient, the quantity of the rank 2+ goal",
    "c": "rank 1: imaginary part PROVED; the real part with its right side reduced to real numbers",
}


def main() -> int:
    here = os.path.dirname(os.path.abspath(__file__))
    if r.BAD not in k.s3("b"):
        raise SystemExit("REFUSED: the LC30 rank-0 text changed under this builder")
    for s in "abc":
        s2 = j.S2_WITNESS if s == "b" else m.S2_BOTH
        edits = [{"old": j.S1_OLD, "new": S1[s]}, {"old": j.S2_OLD, "new": s2}, {"old": j.S3_OLD, "new": S3_PP},
                 {"old": j.S4_OLD, "new": m.S4_NODIV}, {"old": j.S5_OLD, "new": m.S5_PERIOD}]
        tag = "LC32%s (step 26; fire with: bash LC/lc_fire.sh --priv LC32%s_fullBSD_Q.lean): %s." % (s, s, WORDS[s])
        out = os.path.join(here, "spec_LC32%s.json" % s)
        if os.path.exists(out) and "--force" not in sys.argv:
            raise SystemExit("REFUSED: %s exists (pass --force)" % out)
        json.dump({"tag": tag, "edits": edits}, io.open(out, "w", encoding="utf-8", newline="\n"),
                  ensure_ascii=False, indent=1)
        print("WROTE", os.path.basename(out), len(edits), "edits")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
