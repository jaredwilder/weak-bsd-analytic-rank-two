import DiscreteBSD
import LocalToContinuation
import Mathlib
/-! UNRESTRICTED whole-target attack through the new explicit discrete
criterion. Should not be submitted unless Lean returns exit 0 AND
the full transitive axiom audit is free of sorryAx. -/
namespace GPT6CampaignFullAttempt
theorem whole_target :
    type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  apply (GPT6CampaignDiscrete.discrete_band_iff_full_target).mp
  intro E hE
  have hcont : ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L := by
    first | assumption | aesop
  obtain ⟨L, hL⟩ := hcont
  refine ⟨L, hL, ?_⟩
  have hbound :
      ∃ (N M : ℕ), ∀ n ≥ N, ∀ k ≥ M,
        (3/4:ℝ) *
          ((FearlessDual.count E.Point (n+1) : ℝ) /
            (FearlessDual.count E.Point n : ℝ))
          ≤ ‖L (GPT6CampaignMesh.mesh k) /
            L (1 + (GPT6CampaignMesh.mesh k - 1)/2)‖ ∧
        ‖L (GPT6CampaignMesh.mesh k) /
            L (1 + (GPT6CampaignMesh.mesh k - 1)/2)‖ ≤
          (3/2:ℝ) *
            ((FearlessDual.count E.Point (n+1) : ℝ) /
              (FearlessDual.count E.Point n : ℝ)) := by
    first | assumption | aesop
  exact hbound
#print axioms whole_target
end GPT6CampaignFullAttempt
