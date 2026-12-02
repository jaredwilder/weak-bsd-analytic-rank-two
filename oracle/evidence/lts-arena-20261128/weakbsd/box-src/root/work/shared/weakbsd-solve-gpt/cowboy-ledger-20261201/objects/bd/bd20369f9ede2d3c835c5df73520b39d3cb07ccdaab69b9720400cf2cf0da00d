import FearlessMeromorphic
import Mathlib
/-! Explicit rational approach mesh, no existential choice of filters. -/
namespace GPT6CampaignMesh
open Filter
open scoped Topology

noncomputable def mesh (k : ℕ) : ℂ :=
  1 + 1 / ((k : ℂ) + 1)

theorem mesh_tendsto : Tendsto mesh atTop (𝓝[≠] (1:ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).const_add (1:ℂ)
    change Tendsto (fun k : ℕ => (1:ℂ) + 1 / ((k:ℂ)+1)) atTop (𝓝 (1:ℂ))
    simpa [one_div] using h
  · apply Filter.Eventually.of_forall
    intro k
    show mesh k ≠ 1
    unfold mesh
    have hden : ((k:ℂ) + 1) ≠ 0 := by
      have hn : ((k+1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simpa only [Nat.cast_add, Nat.cast_one] using hn
    have hdiv : (1:ℂ) / ((k:ℂ) + 1) ≠ 0 :=
      div_ne_zero (by norm_num) hden
    exact add_ne_left.mpr hdiv

theorem mesh_band_iff (F : ℂ → ℂ) (r : ℕ)
    (hf : MeromorphicAt F 1) :
    meromorphicOrderAt F 1 = r ↔
      ∃ M : ℕ, ∀ k ≥ M,
        (3/4:ℝ)*2^r ≤
          ‖F (mesh k) / F (1 + (mesh k-1)/2)‖ ∧
        ‖F (mesh k) / F (1 + (mesh k-1)/2)‖ ≤
          (3/2:ℝ)*2^r := by
  let l : Filter ℂ := Filter.map mesh atTop
  haveI : l.NeBot := Filter.map_neBot
  have hl : l ≤ 𝓝[≠] (1:ℂ) := mesh_tendsto
  have he := FearlessMeromorphic.meromorphic_band_iff F r l hl hf
  dsimp [l] at he
  simpa [Filter.eventually_map, Filter.eventually_atTop] using he

#print axioms mesh_tendsto
#print axioms mesh_band_iff
end GPT6CampaignMesh
