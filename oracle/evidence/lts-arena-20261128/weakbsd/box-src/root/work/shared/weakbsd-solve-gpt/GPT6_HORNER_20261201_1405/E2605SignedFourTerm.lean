import E2605ActualCoefficientSmoke
/-!
Four genuine coefficients of the rank-three curve E2605 are now
kernel-certified, including both positive and negative signs, and the
REAL signed four-term exponential Fourier subtotal has a strict integer
fixed-point interval at the canonical heat scale. This is a prototype for
the 9033-nonzero-coefficient rational interval witness, not a proof of
the entire L-series or BSD.
-/
namespace GPT6FixedPoint
open FearlessSquarefreeAnalytic
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem E2605_coefficient_9 :
    (W 2605).LFunction 9 = -3 := by
  have h := FearlessSquarefreeCoeff.En_family_coeff_sqfree 2605 (by decide)
    FearlessClose2605Final.squarefree_2605 (by decide) 9 (by decide)
  change (W 2605).LFunction 9 =
    (FearlessSquarefreeCoeff.χJ 2605) 9 * E32Q.LFunction 9 at h
  rw [E32_LFunction_eq_hc] at h
  have hh : hc 9 = -3 := by decide
  have hchi : (FearlessSquarefreeCoeff.χJ 2605) 9 = 1 := by
    change jacobiSym (9:ℤ) 2605 = 1
    norm_num
  simpa [hh,hchi] using h

theorem E2605_coefficient_13 :
    (W 2605).LFunction 13 = -6 := by
  have h := FearlessSquarefreeCoeff.En_family_coeff_sqfree 2605 (by decide)
    FearlessClose2605Final.squarefree_2605 (by decide) 13 (by decide)
  change (W 2605).LFunction 13 =
    (FearlessSquarefreeCoeff.χJ 2605) 13 * E32Q.LFunction 13 at h
  rw [E32_LFunction_eq_hc] at h
  have hh : hc 13 = 6 := by decide
  have hchi : (FearlessSquarefreeCoeff.χJ 2605) 13 = -1 := by
    change jacobiSym (13:ℤ) 2605 = -1
    norm_num
  simpa [hh,hchi] using h

theorem negative_two_term_eq_true_E2605 (q : ℝ) :
    evaluateTerms (decodeGaps 9 [(3,4),(6,0)]) q =
      -((W 2605).LFunction 9:ℝ)*q^9 -
      ((W 2605).LFunction 13:ℝ)*q^13 := by
  simp [decodeGaps,evaluateTerms,E2605_coefficient_9,E2605_coefficient_13]

/-- Valid, genuine signed E2605 Fourier SUBSUM enclosure, using
the canonical C and the exact fixed-point algorithm. -/
theorem actual_E2605_four_coeff_signed_interval :
  let q : ℝ := Real.exp (-FearlessExplicit2605.C)
  let A : ℝ :=
    ((W 2605).LFunction 1:ℝ)*q^1 +
    ((W 2605).LFunction 9:ℝ)*q^9 +
    ((W 2605).LFunction 13:ℝ)*q^13 +
    ((W 2605).LFunction 17:ℝ)*q^17
  ((sparseNodeLower 1000000 999000 1 [(1,16),(2,0)]:ℕ):ℝ)/1000000 -
    ((sparseNodeUpper 1000000 1000000 9 [(3,4),(6,0)]:ℕ):ℝ)/1000000 ≤ A ∧
  A ≤ ((sparseNodeUpper 1000000 1000000 1 [(1,16),(2,0)]:ℕ):ℝ)/1000000 -
    ((sparseNodeLower 1000000 999000 9 [(3,4),(6,0)]:ℕ):ℝ)/1000000 := by
  dsimp
  have hp := E2605_two_term_sparse_node_verified
  have hn := decoded_sparse_interval 1000000 999000 1000000 9
      [(3,4),(6,0)] (by norm_num)
      (Real.exp (-FearlessExplicit2605.C))
      E2605_real_exp_one_coarse.1 E2605_real_exp_one_coarse.2
  rw [two_term_eq_real_E2605_LFunction] at hp
  rw [negative_two_term_eq_true_E2605] at hn
  constructor <;> linarith

#print axioms E2605_coefficient_9
#print axioms E2605_coefficient_13
#print axioms negative_two_term_eq_true_E2605
#print axioms actual_E2605_four_coeff_signed_interval
end GPT6FixedPoint
