import Mathlib
/-!
EXPLICIT MATHEMATICAL NO-GO for the exact E2605 FIRST MOMENT wall:
two ENTIRE complex functions obey the SAME -1 self-dual Fricke
reflection s ↦ 2-s, but have DIFFERENT first central derivative
values at s=1. The odd functional equation alone cannot force
vanishing of the first central derivative. The L-series Euler/arithmetic
structure and new theorem input are indispensable.

This does NOT refute BSD. It refutes an unsound analytic-only
shortcut which the universal proof search was attempting.
-/
namespace GPT6FrickeGate

def oddRankOneModel (z : ℂ) : ℂ := z - 1
def oddRankThreeModel (z : ℂ) : ℂ := (z - 1)^3

theorem rank_one_model_odd_reflection (z : ℂ) :
    oddRankOneModel (2-z) = -oddRankOneModel z := by
  dsimp [oddRankOneModel]
  ring

theorem rank_three_model_odd_reflection (z : ℂ) :
    oddRankThreeModel (2-z) = -oddRankThreeModel z := by
  dsimp [oddRankThreeModel]
  ring

theorem rank_one_model_entire :
    Differentiable ℂ oddRankOneModel := by
  intro z
  change DifferentiableAt ℂ (fun z : ℂ => z - 1) z
  fun_prop

theorem rank_three_model_entire :
    Differentiable ℂ oddRankThreeModel := by
  change Differentiable ℂ (fun z : ℂ => (z-1)^3)
  fun_prop

theorem rank_one_model_first_central_derivative :
    deriv oddRankOneModel 1 = 1 := by
  have hh : HasDerivAt oddRankOneModel 1 1 := by
    change HasDerivAt (fun z : ℂ => z - 1) 1 1
    exact ((hasDerivAt_id (1:ℂ)).sub_const 1)
  exact hh.deriv

theorem rank_three_model_first_central_derivative :
    deriv oddRankThreeModel 1 = 0 := by
  have hfn : ((fun z : ℂ => z-1)^3) = (fun z : ℂ => (z-1)^3) := by
    funext z
    simp only [Pi.pow_apply]
  have hh : HasDerivAt ((fun z : ℂ => z-1)^3) 0 1 := by
    simpa using (((hasDerivAt_id (1:ℂ)).sub_const 1).pow 3)
  rw [hfn] at hh
  exact hh.deriv

theorem odd_fricke_reflection_does_not_determine_first_central_jet :
    ∃ (f g : ℂ → ℂ),
      Differentiable ℂ f ∧ Differentiable ℂ g ∧
      (∀ z, f (2-z) = -f z) ∧
      (∀ z, g (2-z) = -g z) ∧
      deriv f 1 ≠ 0 ∧ deriv g 1 = 0 := by
  refine ⟨oddRankOneModel, oddRankThreeModel,
    rank_one_model_entire, rank_three_model_entire,
    rank_one_model_odd_reflection, rank_three_model_odd_reflection, ?_, ?_⟩
  · rw [rank_one_model_first_central_derivative]
    norm_num
  · exact rank_three_model_first_central_derivative

#print axioms odd_fricke_reflection_does_not_determine_first_central_jet
end GPT6FrickeGate
