import GPT6CampaignPositiveTail
import Mathlib
/-!
SOLVE campaign: independent positive/negative controls.
Positive: the normalized Dirichlet unit has L-series identically 1.
Negative: zero coefficients cannot have positive real tail.
No BSD statements imported as a proof.
-/
namespace GPT6CampaignControls
open Complex

theorem positive_control_delta (x : ℝ) :
    (1/2 : ℝ) < (LSeries LSeries.delta (x:ℂ)).re := by
  rw [LSeries_delta]
  norm_num

theorem negative_control_zero (B : ℝ) :
    ∃ t : ℝ, B ≤ t ∧
      ¬ ((1/2 : ℝ) < (LSeries (0 : ℕ → ℂ) (t : ℂ)).re) := by
  refine ⟨B,le_rfl,?_⟩
  simp [LSeries_zero]

theorem normalization_matters :
    (LSeries LSeries.delta (2:ℂ)).re = 1 ∧
    (LSeries (0 : ℕ → ℂ) (2:ℂ)).re = 0 := by
  simp [LSeries_delta, LSeries_zero]

#print axioms positive_control_delta
#print axioms negative_control_zero
#print axioms normalization_matters
end GPT6CampaignControls
