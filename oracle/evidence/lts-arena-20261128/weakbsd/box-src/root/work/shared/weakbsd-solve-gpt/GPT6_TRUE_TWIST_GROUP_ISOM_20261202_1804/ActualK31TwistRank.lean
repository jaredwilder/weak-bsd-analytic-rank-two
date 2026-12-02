import ActualRationalTwistEmbed
import ActualK31RankAtLeastThree
/-! Native Mordell-Weil rank equivalence of TRUE elliptic curves
E80755 and E2605 over K=Q(sqrt(-31)), with unconditional rank>=3
for both curves. No analytic-rank comparison axiom. -/
namespace GPT6TrueTwistScale
open WeierstrassCurve WeierstrassCurve.Affine CrossCloseOdd GPT6ActualAuxProduct
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
noncomputable section
local instance : Fact (∀ r:ℚ,r^2 ≠ (-31:ℚ)+0*r) := ⟨fun r h => by nlinarith [sq_nonneg r]⟩
local instance : DecidableEq K31 := Classical.decEq _

private theorem actual_80755_field_elliptic : (E80755.baseChange K31).IsElliptic := by
  rw [original_E80755_base_eq_short]
  exact CrossCloseOdd.curve_elliptic ((80755:K31)^2) (by norm_num)

private theorem actual_2605_field_elliptic : (E2605.baseChange K31).IsElliptic := by
  rw [original_E2605_base_eq_short]
  exact CrossCloseOdd.curve_elliptic ((2605:K31)^2) (by norm_num)

private theorem actual_80755_K31_finite : Module.Finite ℤ (E80755.baseChange K31).Point := by
  letI : (E80755.baseChange K31).IsElliptic := actual_80755_field_elliptic
  exact Module.Finite.iff_addGroup_fg.mpr WeierstrassCurve.Affine.fg_point_of_numberField

private theorem actual_2605_K31_finite : Module.Finite ℤ (E2605.baseChange K31).Point := by
  letI : (E2605.baseChange K31).IsElliptic := actual_2605_field_elliptic
  exact Module.Finite.iff_addGroup_fg.mpr WeierstrassCurve.Affine.fg_point_of_numberField

/-- Genuine algebraic Mordell–Weil ranks of actual E80755 and E2605
are IDENTICAL over Q(sqrt(-31)) by an explicit kernel-proved additive
group isomorphism. -/
theorem true_E80755_E2605_K31_MW_rank_equal :
  Module.finrank ℤ (E80755.baseChange K31).Point =
  Module.finrank ℤ (E2605.baseChange K31).Point := by
  letI : Module.Finite ℤ (E80755.baseChange K31).Point := actual_80755_K31_finite
  letI : Module.Finite ℤ (E2605.baseChange K31).Point := actual_2605_K31_finite
  let e:=true_E80755_to_E2605_quadratic_group_equiv
  have hA:=LinearMap.finrank_le_finrank_of_injective
    (f:=e.toAddMonoidHom.toIntLinearMap) e.injective
  have hB:=LinearMap.finrank_le_finrank_of_injective
    (f:=e.symm.toAddMonoidHom.toIntLinearMap) e.symm.injective
  omega

/-- Unconditional native companion E80755 Mordell–Weil rank at
least THREE over K31, despite its separately kernel-proved central
analytic L-value being nonzero over Q. No rank formula assumed. -/
theorem true_E80755_K31_arithmetic_rank_at_least_three :
  3 ≤ Module.finrank ℤ (E80755.baseChange K31).Point := by
  rw [true_E80755_E2605_K31_MW_rank_equal]
  exact GPT6CM31ExactRank.true_E2605_K31_MordellWeil_rank_ge_three

#print axioms true_E80755_E2605_K31_MW_rank_equal
#print axioms true_E80755_K31_arithmetic_rank_at_least_three
end
end GPT6TrueTwistScale
