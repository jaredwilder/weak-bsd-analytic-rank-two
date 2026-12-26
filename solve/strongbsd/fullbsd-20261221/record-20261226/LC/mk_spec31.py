"""mk_spec31.py - LC31a/b/c specs (step 25): three whole-proof kernel runs on base LC27a.

  S1  rank 1, first theorem   witness q, then the complex identity split into its real and imaginary parts
  S2  rank 2+, first theorem  rewritten on the normalized derivative (hre), then witness q
  S3  rank 0                  denominator of t divides torsion^2 (LC30d) + the count as two one-sided bounds (LC30c)
  S4  rank 2+ formula         index AND factorial cleared: no division left
  S5  rank 1 formula          index cleared and divided by the period
LC31a carries all five; LC31b only the two first-theorem edits (S1, S2) over LC30d's others; LC31c only the two
formula edits (S4, S5) over LC30d's others.      usage: python -u LC/mk_spec31.py [--force]
"""
import io
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mk_spec29 as j  # noqa: E402
import mk_spec30 as k  # noqa: E402
import mk_spec30r as r  # noqa: E402

S1_REIM = ("            field_simp [hnC']\n          refine ⟨" + j.QEXPR + ", ?_⟩\n"
           "          refine Complex.ext ?Q1_rank_one_real_part_of_the_derivative_is_the_arithmetic_number_times_period_times_regulator "
           "?Q1_rank_one_derivative_has_no_imaginary_part\n        exact hval")
S2_BOTH = ("Affine.Point.regulator E\n      rw [hre]\n      refine ⟨" + j.QEXPR + ", "
           "?Q1_rank_two_up_normalized_derivative_is_the_arithmetic_number_times_period_times_regulator⟩")
S3_DEN = k.s3("a").replace(r.BAD, r.GOOD)
S3_NEW = S3_DEN.replace(k.COUNT_OLD, k.COUNT_TWO)
S4_NODIV = ("      · have hLCn2 : ((n : ℝ)) ^ 2 ≠ 0 := " + j.NNE + "\n"
            "        rw [← mul_div_assoc, eq_div_iff hLCn2]\n"
            "        rw [div_mul_eq_mul_div, div_eq_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]\n"
            "        refine ?Q2a_rank_two_up_index_squared_times_derivative_is_arithmetic_number_times_period_times_gram_determinant_times_factorial")
S5_PERIOD = ("iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one]\n"
             "        have hLCn2 : ((n : ℝ)) ^ 2 ≠ 0 := " + j.NNE + "\n"
             "        rw [← mul_div_assoc, eq_div_iff hLCn2]\n"
             "        rw [mul_right_comm, ← div_eq_iff hper.ne']\n"
             "        refine ?Q2a_rank_one_index_squared_times_derivative_over_the_period_is_arithmetic_number_times_height_of_the_generator")

OLD = {"S1": j.S1_OLD, "S2": j.S2_OLD, "S3": j.S3_OLD, "S4": j.S4_OLD, "S5": j.S5_OLD}
PREV = {"S1": j.S1_WITNESS, "S2": j.S2_WITNESS, "S3": S3_DEN, "S4": j.S4_CLEAR, "S5": j.S5_CLEAR}
NEW = {"S1": S1_REIM, "S2": S2_BOTH, "S3": S3_NEW, "S4": S4_NODIV, "S5": S5_PERIOD}
ROUTES = {
    "a": (("S1", "S2", "S3", "S4", "S5"), "all five goals carry this step's argument"),
    "b": (("S1", "S2"), "the two first-theorem goals: rank 1 split into real and imaginary parts, rank 2+ on the normalized derivative"),
    "c": (("S4", "S5"), "the two positive-rank formulas: rank 2+ with no division left, rank 1 divided by the period"),
}


def main() -> int:
    here = os.path.dirname(os.path.abspath(__file__))
    if r.BAD not in k.s3("a") or k.COUNT_OLD not in S3_DEN:
        raise SystemExit("REFUSED: the LC30 rank-0 text changed under this builder")
    for s, (new_sites, words) in ROUTES.items():
        edits = [{"old": OLD[x], "new": (NEW if x in new_sites else PREV)[x]} for x in ("S1", "S2", "S3", "S4", "S5")]
        tag = "LC31%s (step 25; fire with: bash LC/lc_fire.sh --priv LC31%s_fullBSD_Q.lean): %s." % (s, s, words)
        out = os.path.join(here, "spec_LC31%s.json" % s)
        if os.path.exists(out) and "--force" not in sys.argv:
            raise SystemExit("REFUSED: %s exists (pass --force)" % out)
        json.dump({"tag": tag, "edits": edits}, io.open(out, "w", encoding="utf-8", newline="\n"),
                  ensure_ascii=False, indent=1)
        print("WROTE", os.path.basename(out), len(edits), "edits")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
