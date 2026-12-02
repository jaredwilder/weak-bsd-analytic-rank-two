import E2605SignedFourTerm
/-!
A concrete, ACTUAL signed Fourier subsum inequality for the genuine rank-3
elliptic curve y²=x³−2605²x. All four coefficients and the canonical
analytic exponential are fully checked in Lean. This does NOT establish
the sign of the full heat series (whose other terms can cancel it) or BSD.
-/
namespace GPT6FixedPoint
open FearlessSquarefreeAnalytic

theorem E2605_actual_signed_fourterm_integer_enclosure :
    let q : ℝ := Real.exp (-FearlessExplicit2605.C)
    let A : ℝ :=
      ((W 2605).LFunction 1:ℝ)*q^1 +
      ((W 2605).LFunction 9:ℝ)*q^9 +
      ((W 2605).LFunction 13:ℝ)*q^13 +
      ((W 2605).LFunction 17:ℝ)*q^17
    (-6034757 / 1000000 : ℝ) ≤ A ∧
      A ≤ (-5895500 / 1000000 : ℝ) := by
  have hpl : sparseNodeLower 1000000 999000 1 [(1,16),(2,0)] =
      2965243 := by decide
  have hpu : sparseNodeUpper 1000000 1000000 1 [(1,16),(2,0)] =
      3000000 := by decide
  have hnl : sparseNodeLower 1000000 999000 9 [(3,4),(6,0)] =
      8895500 := by decide
  have hnu : sparseNodeUpper 1000000 1000000 9 [(3,4),(6,0)] =
      9000000 := by decide
  obtain ⟨hl,hu⟩ := actual_E2605_four_coeff_signed_interval
  rw [hpl,hnu] at hl
  rw [hpu,hnl] at hu
  dsimp
  constructor <;> norm_num at * <;> linarith

theorem E2605_actual_signed_fourterm_strictly_negative :
    let q : ℝ := Real.exp (-FearlessExplicit2605.C)
    ((W 2605).LFunction 1:ℝ)*q^1 +
      ((W 2605).LFunction 9:ℝ)*q^9 +
      ((W 2605).LFunction 13:ℝ)*q^13 +
      ((W 2605).LFunction 17:ℝ)*q^17 < 0 := by
  have hh := E2605_actual_signed_fourterm_integer_enclosure.2
  dsimp at hh ⊢
  linarith

#print axioms E2605_actual_signed_fourterm_integer_enclosure
#print axioms E2605_actual_signed_fourterm_strictly_negative
end GPT6FixedPoint
