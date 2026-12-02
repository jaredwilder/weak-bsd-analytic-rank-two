import ActualRationalTwistEmbed
/-! True point-level formula for the new native GROUP isomorphism:
the ordinary x/y point over the actual K31 quadratic field transforms
by u²/u³, where u=1/sqrt(-31). -/
namespace GPT6TrueTwistScale
open WeierstrassCurve WeierstrassCurve.Affine CrossCloseOdd GPT6ActualAuxProduct
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
noncomputable section
local instance : Fact (∀ r:ℚ,r^2 ≠ (-31:ℚ)+0*r) := ⟨fun r h => by nlinarith [sq_nonneg r]⟩
local instance : DecidableEq K31 := Classical.decEq _

theorem true_quadratic_group_equiv_apply_some
    (x y:K31) (h:(E80755.baseChange K31).Nonsingular x y) :
    ∃ h' : (E2605.baseChange K31).Nonsingular
       ((sqrtNeg31⁻¹)^2*x) ((sqrtNeg31⁻¹)^3*y),
    true_E80755_to_E2605_quadratic_group_equiv (Point.some x y h) =
      Point.some _ _ h' := by
  have hSrc:(W ((80755:K31)^2)).Nonsingular x y := by
    rw [←original_E80755_base_eq_short]
    exact h
  have hb : ((80755:K31)^2)≠0 := by norm_num
  have hu : sqrtNeg31⁻¹ ≠0 := inv_ne_zero true_sqrt_minus31_ne_zero
  have hPt := scale_nonsingular ((80755:K31)^2) sqrtNeg31⁻¹ hb hu hSrc
  have htgt : (E2605.baseChange K31).Nonsingular ((sqrtNeg31⁻¹)^2*x) ((sqrtNeg31⁻¹)^3*y) := by
    rw [original_E2605_base_eq_short,←actual_twist_quartic_coefficient]
    exact hPt
  refine ⟨htgt,?_⟩
  unfold true_E80755_to_E2605_quadratic_group_equiv
  rfl

#print axioms true_quadratic_group_equiv_apply_some
end
end GPT6TrueTwistScale
