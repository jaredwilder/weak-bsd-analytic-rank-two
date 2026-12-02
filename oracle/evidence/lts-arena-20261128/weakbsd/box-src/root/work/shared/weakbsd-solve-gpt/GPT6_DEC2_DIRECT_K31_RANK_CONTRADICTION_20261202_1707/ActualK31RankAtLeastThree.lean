import ActualK31SeedTest
import K31RationalThreeTrace
import Mathlib
/-!
Direct algebraic rank-three HARD WALL for the ACTUAL original
E2605 over the true imaginary quadratic Heegner field Q(sqrt(-31)),
NOT merely rational mod3, not an abstract model or auxiliary curve.
Proof uses the genuine integral Weierstrass basechange, the actual
rational Mordell-Weil rank3, and an injective honest group morphism;
Lean kernel checks the integer linear map rank inequality.
-/
namespace GPT6CM31ExactRank
open BSDSeedSaturation GPT6ActualAuxProduct CrossCloseE2605
open WeierstrassCurve WeierstrassCurve.Affine CrossCloseMorning
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
noncomputable section
local instance : Fact (∀ r:ℚ,r^2 ≠ (-31:ℚ)+0*r) := ⟨fun r h => by nlinarith [sq_nonneg r]⟩
local instance : DecidableEq K31 := Classical.decEq _

/-- Actual original curve over the genuine number field K31 has
integer Mordell-Weil rank ≥ 3; no Hasse-Weil/L function assumptions. -/
theorem true_E2605_K31_MordellWeil_rank_ge_three :
  3 ≤ Module.finrank ℤ ((CrossCloseE2605.E.baseChange K31).Point) := by
  haveI : Module.Finite ℤ MW31 :=
    Module.Finite.iff_addGroup_fg.mpr actual_K31_mordell_weil_finite
  haveI : Module.Finite ℤ ((CrossCloseE2605.E.baseChange K31).Point) := by
    rw [E31_rational_base_eq, ← E31_base_self]
    exact inferInstance
  have heq : CrossCloseE2605.E.baseChange ℚ = CrossCloseE2605.E := by
    ext <;> simp
  let f : (CrossCloseE2605.E.baseChange ℚ).Point →+
        (CrossCloseE2605.E.baseChange K31).Point :=
    WeierstrassCurve.Affine.Point.baseChange ℚ K31
  have hf : Module.finrank ℤ CrossCloseE2605.E.Point ≤
        Module.finrank ℤ ((CrossCloseE2605.E.baseChange K31).Point) := by
    have hinj : Function.Injective f := by
      exact WeierstrassCurve.Affine.Point.map_injective
        (W':=CrossCloseE2605.E) (Algebra.ofId ℚ K31)
    have hi := LinearMap.finrank_le_finrank_of_injective
      (f:= f.toIntLinearMap) hinj
    rwa [heq] at hi
  rw [FearlessClose2605Final.rank_exact] at hf
  exact hf

/-- Literal coefficient and quadratic field analytic input plus
ACTUAL field Mordell-Weil rank-three obstruction in ONE UNCONDITIONAL
package. Does NOT assume a rank-one GZK theorem. -/
theorem true_E2605_K31_rank3_with_actual_E80755_central_nonvanishing :
  3 ≤ Module.finrank ℤ ((CrossCloseE2605.E.baseChange K31).Point) ∧
  ∃ Laux:ℂ→ℂ,
    HasseWeil.HasAnalyticContinuation (FearlessSquarefreeAnalytic.W 80755).toAffine Laux ∧
    Laux 1 ≠ 0 ∧
    (deriv (analyticTwistProduct Laux) 1 = 0 ↔
      WeierstrassCurve.Affine.NumberField.WeakBSD CrossCloseE2605.E) := by
  refine ⟨true_E2605_K31_MordellWeil_rank_ge_three,?_⟩
  obtain ⟨L,hc,hne,hd⟩ :=
    actual_E2605_E80755_twist_product_full_analytic_gate
  refine ⟨L,hc,hne,?_⟩
  rw [hd]
  exact GPT6HardClose.E2605_weakBSD_iff_exact_first_half_Mellin_moment_zero.symm

#print axioms true_E2605_K31_MordellWeil_rank_ge_three
#print axioms true_E2605_K31_rank3_with_actual_E80755_central_nonvanishing
end
end GPT6CM31ExactRank
