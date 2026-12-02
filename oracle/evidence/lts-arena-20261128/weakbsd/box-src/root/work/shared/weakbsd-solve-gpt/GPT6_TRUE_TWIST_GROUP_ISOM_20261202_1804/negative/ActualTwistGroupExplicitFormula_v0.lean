import CastPointTransport
import ActualK31TwistGroup
/-! Robust actual-group isomorphism by FOUR composable and
kernel-explicit additive equivalences, including exact point
transport over curve-coefficient equalities. -/
namespace GPT6TrueTwistScale
open WeierstrassCurve WeierstrassCurve.Affine CrossCloseOdd GPT6ActualAuxProduct
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
noncomputable section
local instance : Fact (∀ r:ℚ,r^2 ≠ (-31:ℚ)+0*r) := ⟨fun r h => by nlinarith [sq_nonneg r]⟩
local instance : DecidableEq K31 := Classical.decEq _

@[simp] theorem scaleEquiv_some {K:Type*} [Field K] [CharZero K] [DecidableEq K]
    (b u:K) (hb:b≠0) (hu:u≠0) (x y:K)
    (h:(W b).Nonsingular x y) :
  scaleEquiv b u hb hu (Point.some x y h) =
   Point.some (u^2*x) (u^3*y) (scale_nonsingular b u hb hu h) := rfl

/-- Same true original E80755(K31)≃+E2605(K31), now as explicit
composition of two coefficient casts and one quartic scaling.
No reliance on tactic-generated Eq.rec transports at use sites. -/
noncomputable def actualTwistGroupExplicit :
    (E80755.baseChange K31).Point ≃+ (E2605.baseChange K31).Point :=
  (changeCurvePoints original_E80755_base_eq_short).trans
    ((scaleEquiv ((80755:K31)^2) sqrtNeg31⁻¹
      (by norm_num) (inv_ne_zero true_sqrt_minus31_ne_zero)).trans
       ((changeCurvePoints (congrArg W actual_twist_quartic_coefficient)).trans
          (changeCurvePoints original_E2605_base_eq_short.symm)))

/-- Exactly the true original x/y-to-x'/y' formula, with the point
additive-group equivalence, NOT just a coordinate-curve identity. -/
theorem actualTwistGroupExplicit_some (x y:K31)
    (h:(E80755.baseChange K31).Nonsingular x y) :
    ∃ h':(E2605.baseChange K31).Nonsingular
       ((sqrtNeg31⁻¹)^2*x) ((sqrtNeg31⁻¹)^3*y),
      actualTwistGroupExplicit (Point.some x y h)=
        Point.some _ _ h' := by
  have hSrc:(W ((80755:K31)^2)).Nonsingular x y := by
    rw [←original_E80755_base_eq_short]
    exact h
  have hb : ((80755:K31)^2)≠0 := by norm_num
  have hu : sqrtNeg31⁻¹ ≠0 := inv_ne_zero true_sqrt_minus31_ne_zero
  have hPt := scale_nonsingular ((80755:K31)^2) sqrtNeg31⁻¹ hb hu hSrc
  have htgt : (E2605.baseChange K31).Nonsingular
       ((sqrtNeg31⁻¹)^2*x) ((sqrtNeg31⁻¹)^3*y) := by
    rw [original_E2605_base_eq_short,←actual_twist_quartic_coefficient]
    exact hPt
  refine ⟨htgt,?_⟩
  simp only [actualTwistGroupExplicit,AddEquiv.trans_apply,
     changeCurvePoints_some,scaleEquiv_some]
  rfl

#print axioms scaleEquiv_some
#print axioms actualTwistGroupExplicit
#print axioms actualTwistGroupExplicit_some
end
end GPT6TrueTwistScale
