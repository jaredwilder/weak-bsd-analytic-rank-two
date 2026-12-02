import RankCrossingRoute
/-! Positive and negative controls for the finite sign certificate. -/
namespace FearlessSignVariation
open Set
open scoped BigOperators
theorem one_root_partition_control :
    ∃ S : Finset ℝ, S⊆{(2:ℝ)} ∧ ∀ t>1,
      0≤(t-2)*∏ x ∈ S, (Real.log t^2-Real.log x^2) := by
  classical
  apply sign_partition (fun t:ℝ=>t-2) {(2:ℝ)} 1 le_rfl
  · fun_prop
  · intro t
    simp
    constructor
    · intro h
      rw [h]
      norm_num
    · intro h
      linarith
  · exact ⟨2,fun t ht=>sub_pos.mpr ht⟩

theorem empty_partition_rejected :
    ¬ (∀ t>1, 0≤(t-2)*∏ x ∈ (∅:Finset ℝ), (Real.log t^2-Real.log x^2)) := by
  intro h
  have hh := h (3/2) (by norm_num)
  norm_num at hh

#print axioms one_root_partition_control
#print axioms empty_partition_rejected
end FearlessSignVariation
