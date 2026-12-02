import MeshProof
import Mathlib
/-! Genuine mesh controls: the eventual band sees analytic order,
whereas checking only one mesh point gives false positives. -/
namespace GPT6CampaignMeshControls
open GPT6CampaignMesh

theorem positive_eventual_band (r : ℕ) :
  ∃ M : ℕ, ∀ k ≥ M,
    (3/4:ℝ)*2^r ≤
      ‖((mesh k)-(1:ℂ))^r /
        ((1+(mesh k-1)/2)-(1:ℂ))^r‖ ∧
    ‖((mesh k)-(1:ℂ))^r /
        ((1+(mesh k-1)/2)-(1:ℂ))^r‖ ≤
      (3/2:ℝ)*2^r := by
  apply (mesh_band_iff
    (F := fun z : ℂ => (z-1)^r) r (by fun_prop)).mp
  have ha : AnalyticAt ℂ (fun z : ℂ => (z-1)^r) 1 := by fun_prop
  have he : analyticOrderAt (fun z : ℂ => (z-1)^r) 1 = r := by
    change analyticOrderAt ((· - (1:ℂ))^r) 1 = r
    exact analyticOrderAt_centeredMonomial
  rw [ha.meromorphicOrderAt_eq, he]
  rfl

theorem single_point_false_positive :
    let F : ℂ → ℂ := fun z => 1 + 3*(z-1)
    analyticOrderAt F 1 = 0 ∧
    (3/4:ℝ)*2^1 ≤
       ‖F (mesh 0) / F (1 + (mesh 0-1)/2)‖ ∧
    ‖F (mesh 0) / F (1 + (mesh 0-1)/2)‖ ≤
       (3/2:ℝ)*2^1 := by
  dsimp
  constructor
  · have hf : AnalyticAt ℂ (fun z : ℂ => 1 + 3*(z-1)) 1 := by fun_prop
    apply hf.analyticOrderAt_eq_zero.mpr
    norm_num
  · norm_num [mesh]

#print axioms positive_eventual_band
#print axioms single_point_false_positive
end GPT6CampaignMeshControls
