"""mk_spec30.py - LC30a/b/c specs (step 24): the rank-0 whole-number goal of LC29h gets real arithmetic under it.

LC29h left, at rank 0:  exists k, t * |torsion|^2 = k   and   k = |Sha| * Tamagawa.
  LC30a  the whole number is PROVED from a divisibility: the denominator of t divides |torsion|^2
  LC30b  that divisibility is PROVED from prime powers: every prime power dividing t.den divides |torsion|^2
  LC30c  the count k = |Sha| * Tamagawa as two one-sided bounds
The other four sites carry LC29h's edits unchanged.      usage: python -u LC/mk_spec30.py [--force]
"""
import io
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mk_spec29 as j  # noqa: E402

TN = "(Nat.card ↥(AddCommGroup.torsion (Affine.Point E))) ^ 2"
INT_HOLE = ("      have hLCint : ∃ k : ℕ, t * " + j.TORS2 + " = (k : ℚ) := "
            "?Q2a_rank0_the_L_value_ratio_times_torsion_squared_is_a_whole_number\n")
INT_PROOF = ("      have hLCint : ∃ k : ℕ, t * " + j.TORS2 + " = (k : ℚ) := by\n"
             "        obtain ⟨c, hc⟩ := hLCden\n"
             "        refine ⟨t.num.natAbs * c, ?_⟩\n"
             "        have h1n : (t.num : ℚ) = ((t.num.natAbs : ℕ) : ℚ) := by exact_mod_cast (Int.natAbs_of_nonneg (Rat.num_pos.mpr hLCt).le).symm\n"
             "        have hT : " + j.TORS2 + " = (t.den : ℚ) * (c : ℚ) := by exact_mod_cast hc\n"
             "        rw [hT, Nat.cast_mul, ← h1n]\n"
             "        linear_combination (c : ℚ) * Rat.mul_den_eq_num t\n")
DEN_HOLE = ("      have hLCden : t.den ∣ " + TN + " := "
            "?Q2a_rank0_denominator_of_the_L_value_ratio_divides_torsion_squared\n")
DEN_FROM_PP = ("      have hLCpp : ∀ p k : ℕ, p.Prime → p ^ k ∣ t.den → p ^ k ∣ " + TN + " := "
               "?Q2a_rank0_every_prime_power_in_the_denominator_of_the_L_value_ratio_divides_torsion_squared\n"
               "      have hLCden : t.den ∣ " + TN + " := (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr hLCpp\n")
COUNT_OLD = "      refine hk.trans ?Q2a_rank0_that_whole_number_is_sha_times_tamagawa"
COUNT_TWO = ("      refine hk.trans (le_antisymm ?Q2a_rank0_the_whole_number_is_at_most_sha_times_tamagawa "
             "?Q2a_rank0_sha_times_tamagawa_is_at_most_the_whole_number)")


def s3(variant: str) -> str:
    base = j.S3_INTEGRAL
    if INT_HOLE not in base or COUNT_OLD not in base:
        raise SystemExit("REFUSED: the LC29 rank-0 text changed under this builder")
    if variant == "a":
        return base.replace(INT_HOLE, DEN_HOLE + INT_PROOF)
    if variant == "b":
        return base.replace(INT_HOLE, DEN_FROM_PP + INT_PROOF)
    return base.replace(COUNT_OLD, COUNT_TWO)


WORDS = {
    "a": "rank 0: the whole number is PROVED from one divisibility - the denominator of the L-value ratio divides torsion squared",
    "b": "rank 0: that divisibility is PROVED from prime powers - every prime power dividing the denominator divides torsion squared",
    "c": "rank 0: the count (whole number = Sha times Tamagawa) as two one-sided bounds",
}


def main() -> int:
    here = os.path.dirname(os.path.abspath(__file__))
    for s in "abc":
        edits = [dict(j.E[k]) for k in ("S1w", "S2w", "S4c", "S5c")] + [{"old": j.S3_OLD, "new": s3(s)}]
        tag = "LC30%s (step 24; fire with: bash LC/lc_fire.sh --priv LC30%s_fullBSD_Q.lean): %s." % (s, s, WORDS[s])
        out = os.path.join(here, "spec_LC30%s.json" % s)
        if os.path.exists(out) and "--force" not in sys.argv:
            raise SystemExit("REFUSED: %s exists (pass --force)" % out)
        json.dump({"tag": tag, "edits": edits}, io.open(out, "w", encoding="utf-8", newline="\n"),
                  ensure_ascii=False, indent=1)
        print("WROTE", os.path.basename(out), len(edits), "edits")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
