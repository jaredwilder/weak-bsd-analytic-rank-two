"""mk_spec29.py - LC29a..h specs (step 23, /jspace): eight routes at the five goals left on base LC27a.

Sites in LC27a (each anchor must be unique; lc_shot.py refuses otherwise):
  S1  rank-1 rationality      after `field_simp [hnC']` inside hval
  S2  rank 2+ rationality     the `done` under `show ∃ q0 : ℚ, ...`
  S3  rank-0 formula          the `trace_state` after hq0 (p-part theorem)
  S4  rank 2+ formula         `· trace_state`
  S5  rank-1 formula          the `trace_state` after `rw [hr1, iteratedDeriv_one, ...]`
usage: python -u LC/mk_spec29.py [--force]
"""
import io
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mk_spec28 as m  # noqa: E402

QEXPR = ("(Nat.card ↥(Affine.tateShafarevich E) : ℚ) * (Projective.tamagawaProduct (toProjective E) : ℚ) / "
         "(Nat.card ↥(AddCommGroup.torsion (Affine.Point E)) : ℚ) ^ (2 : ℕ)")
TORS2 = "(↑(Nat.card ↥(AddCommGroup.torsion (Affine.Point E))) : ℚ) ^ (2 : ℕ)"
NNE = ("pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by first | exact hn | exact hn.ne' | "
       "exact Nat.pos_iff_ne_zero.mp hn | omega))")

S1_OLD = "            field_simp [hnC']\n        exact hval"
S2_OLD = "Affine.Point.regulator E\n      done"
S3_OLD = m.OLD
S4_OLD = "      · trace_state"
S5_OLD = "iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one]\n        trace_state"

S1_WITNESS = ("            field_simp [hnC']\n          refine ⟨" + QEXPR + ", "
              "?Q1_rank_one_derivative_is_the_arithmetic_number_times_period_times_regulator⟩\n        exact hval")
S2_WITNESS = ("Affine.Point.regulator E\n      refine ⟨" + QEXPR + ", "
              "?Q1_rank_two_up_leading_coefficient_is_the_arithmetic_number_times_period_times_regulator⟩")
S2_REWRITE = ("Affine.Point.regulator E\n      rw [hre]\n      refine "
              "?Q1_rank_two_up_normalized_derivative_is_a_rational_multiple_of_period_times_regulator")
S3_INTEGRAL = m.PRE + """      have hLCq' := hLCq
      rw [hq] at hLCq' ⊢
      have hLCne : ∀ {a b c : ℚ}, 0 < a * b / c → c ≠ 0 := fun h hz => by rw [hz, div_zero] at h; exact lt_irrefl _ h
      refine (eq_div_iff (hLCne hLCq')).mpr ?_
      have hLCint : ∃ k : ℕ, t * """ + TORS2 + """ = (k : ℚ) := ?Q2a_rank0_the_L_value_ratio_times_torsion_squared_is_a_whole_number
      obtain ⟨k, hk⟩ := hLCint
      refine hk.trans ?Q2a_rank0_that_whole_number_is_sha_times_tamagawa"""
S3_TWOSIDED = m.PRE + """      have hLCle : ∀ ℓ : ℕ, ℓ.Prime → padicValNat ℓ (t.num.natAbs * q.den) ≤ padicValNat ℓ (q.num.natAbs * t.den) := ?Q2a_rank0_valuation_of_the_L_value_ratio_is_at_most_that_of_the_arithmetic_number
      have hLCge : ∀ ℓ : ℕ, ℓ.Prime → padicValNat ℓ (q.num.natAbs * t.den) ≤ padicValNat ℓ (t.num.natAbs * q.den) := ?Q2a_rank0_valuation_of_the_arithmetic_number_is_at_most_that_of_the_L_value_ratio
      have hLCv : ∀ ℓ : ℕ, ℓ.Prime → padicValNat ℓ (t.num.natAbs * q.den) = padicValNat ℓ (q.num.natAbs * t.den) := fun ℓ hℓ => le_antisymm (hLCle ℓ hℓ) (hLCge ℓ hℓ)
""" + m.BODY["a"].split("\n", 1)[1]
S4_CLEAR = ("      · have hLCn2 : ((n : ℝ)) ^ 2 ≠ 0 := " + NNE + "\n"
            "        rw [← mul_div_assoc, eq_div_iff hLCn2]\n"
            "        refine ?Q2a_rank_two_up_index_squared_times_normalized_derivative_is_arithmetic_number_times_period_times_gram_determinant")
S5_CLEAR = ("iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one]\n"
            "        have hLCn2 : ((n : ℝ)) ^ 2 ≠ 0 := " + NNE + "\n"
            "        rw [← mul_div_assoc, eq_div_iff hLCn2]\n"
            "        refine ?Q2a_rank_one_index_squared_times_derivative_is_arithmetic_number_times_period_times_height_of_the_generator")

E = {"S1w": {"old": S1_OLD, "new": S1_WITNESS}, "S2w": {"old": S2_OLD, "new": S2_WITNESS},
     "S2r": {"old": S2_OLD, "new": S2_REWRITE}, "S3i": {"old": S3_OLD, "new": S3_INTEGRAL},
     "S3t": {"old": S3_OLD, "new": S3_TWOSIDED}, "S4c": {"old": S4_OLD, "new": S4_CLEAR},
     "S5c": {"old": S5_OLD, "new": S5_CLEAR}}

ROUTES = {
    "a": (["S3i"], "rank 0: the L-value ratio times torsion squared is a WHOLE NUMBER, and that whole number is Sha times Tamagawa (integrality split off from the count)"),
    "b": (["S3t"], "rank 0: at every prime two one-sided valuation bounds, joined by antisymmetry"),
    "c": (["S2w"], "rank 2+: the rationality goal is answered with the arithmetic number itself as the witness; the goal left is the formula"),
    "d": (["S1w"], "rank 1: the rationality goal is answered with the arithmetic number itself as the witness; the goal left is the formula"),
    "e": (["S4c"], "rank 2+ formula with the index cleared: n^2 times the normalized derivative = q * period * Gram determinant of the chosen points"),
    "f": (["S5c"], "rank 1 formula with the index cleared: n^2 * L'(1) = q * period * canonical height of the chosen generator"),
    "g": (["S2r"], "rank 2+ rationality restated on the normalized derivative, the same quantity the p-part theorem speaks of"),
    "h": (["S1w", "S2w", "S3i", "S4c", "S5c"], "ALL FIVE goals moved at once: witnesses for both rationality goals, the integrality split at rank 0, the index cleared in both positive-rank formulas"),
}


def main() -> int:
    here = os.path.dirname(os.path.abspath(__file__))
    for s, (keys, words) in ROUTES.items():
        tag = "LC29%s (step 23; fire with: bash LC/lc_fire.sh --priv LC29%s_fullBSD_Q.lean): %s." % (s, s, words)
        spec = {"tag": tag, "edits": [dict(E[k]) for k in keys]}
        out = os.path.join(here, "spec_LC29%s.json" % s)
        if os.path.exists(out) and "--force" not in sys.argv:
            raise SystemExit("REFUSED: %s exists (pass --force)" % out)
        json.dump(spec, io.open(out, "w", encoding="utf-8", newline="\n"), ensure_ascii=False, indent=1)
        print("WROTE", os.path.basename(out), len(keys), "edit(s)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
