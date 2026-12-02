import ScaleGroupEquiv
import K31TwistModel
import ActualQuadraticSplitting
/-! True original E80755 and E2605 elliptic Mordell–Weil GROUPS
are isomorphic over the actual quadratic number field Q(sqrt(-31)),
with the explicit Galois-anti-invariant scalar.
This promotes the previously verified equation-only quadratic
coordinate change to a full native elliptic group equivalence. -/
namespace GPT6TrueTwistScale
open WeierstrassCurve WeierstrassCurve.Affine CrossCloseOdd GPT6ActualAuxProduct
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
noncomputable section
local instance : Fact (∀ r:ℚ,r^2 ≠ (-31:ℚ)+0*r) := ⟨fun r h => by nlinarith [sq_nonneg r]⟩
local instance : DecidableEq K31 := Classical.decEq _

abbrev E80755 := (FearlessSquarefreeAnalytic.W 80755).toAffine
abbrev E2605 := (FearlessSquarefreeAnalytic.W 2605).toAffine

theorem original_E80755_base_eq_short :
  E80755.baseChange K31=W ((80755:K31)^2) := by
  ext <;> norm_num [E80755,FearlessSquarefreeAnalytic.W,
    FearlessSquarefreeCoeff.EnQ,W,curve,WeierstrassCurve.baseChange]

theorem original_E2605_base_eq_short :
  E2605.baseChange K31=W ((2605:K31)^2) := by
  ext <;> norm_num [E2605,FearlessSquarefreeAnalytic.W,
    FearlessSquarefreeCoeff.EnQ,W,curve,WeierstrassCurve.baseChange]

private theorem sqrt_inverse_power_four :
    (sqrtNeg31⁻¹)^4=(1/961:K31) := by
  rw [inv_pow]
  have he : sqrtNeg31^4=(961:K31) := by
    calc
      sqrtNeg31^4=(sqrtNeg31^2)^2 := by ring
      _ = (-31:K31)^2 := by rw [true_sqrt_minus31]
      _ = 961 := by norm_num
  rw [he]
  norm_num

theorem actual_twist_quartic_coefficient :
    ((80755:K31)^2)*(sqrtNeg31⁻¹)^4 = (2605:K31)^2 := by
  rw [sqrt_inverse_power_four]
  norm_num

/-- First genuine ADDITIVE GROUP EQUIVALENCE of the two actual
elliptic curves over the genuine number field Q(sqrt(-31)).
E80755(K31) ≃+ E2605(K31), not a coordinate-only map. -/
noncomputable def true_E80755_to_E2605_quadratic_group_equiv :
    (E80755.baseChange K31).Point ≃+
    (E2605.baseChange K31).Point := by
  rw [original_E80755_base_eq_short, original_E2605_base_eq_short]
  let u:K31 := sqrtNeg31⁻¹
  have hu:u≠0 := inv_ne_zero true_sqrt_minus31_ne_zero
  have hb : ((80755:K31)^2)≠0 := by norm_num
  have hpar : ((80755:K31)^2)*u^4=(2605:K31)^2 :=
    actual_twist_quartic_coefficient
  simpa only [hpar] using scaleEquiv ((80755:K31)^2) u hb hu

#print axioms original_E80755_base_eq_short
#print axioms original_E2605_base_eq_short
#print axioms actual_twist_quartic_coefficient
#print axioms true_E80755_to_E2605_quadratic_group_equiv
end
end GPT6TrueTwistScale
