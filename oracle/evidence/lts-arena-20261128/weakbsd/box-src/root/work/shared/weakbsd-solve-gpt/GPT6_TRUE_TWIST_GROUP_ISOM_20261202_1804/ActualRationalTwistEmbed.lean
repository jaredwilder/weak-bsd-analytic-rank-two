import ActualK31TwistGroup
import ActualAntiClassTwist
/-! Honest elliptic Mordell–Weil GROUP embedding from E80755(Q)
into E2605(Q(sqrt(-31))). This is a genuine additive group hom,
not a coordinate-only map. -/
namespace GPT6TrueTwistScale
open WeierstrassCurve WeierstrassCurve.Affine CrossCloseOdd GPT6ActualAuxProduct
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
noncomputable section
local instance : Fact (∀ r:ℚ,r^2 ≠ (-31:ℚ)+0*r) := ⟨fun r h => by nlinarith [sq_nonneg r]⟩
local instance : DecidableEq K31 := Classical.decEq _

noncomputable def true_E80755_rational_twist_hom :
  (E80755.baseChange ℚ).Point →+ (E2605.baseChange K31).Point :=
  true_E80755_to_E2605_quadratic_group_equiv.toAddMonoidHom.comp
    (emb31 E80755)

theorem true_E80755_rational_twist_hom_injective :
    Function.Injective true_E80755_rational_twist_hom := by
  exact true_E80755_to_E2605_quadratic_group_equiv.injective.comp
    (emb31_injective E80755)

theorem true_E80755_rational_twist_point_zero :
  true_E80755_rational_twist_hom 0=0 := map_zero _

#print axioms true_E80755_rational_twist_hom_injective
#print axioms true_E80755_rational_twist_point_zero
end
end GPT6TrueTwistScale
