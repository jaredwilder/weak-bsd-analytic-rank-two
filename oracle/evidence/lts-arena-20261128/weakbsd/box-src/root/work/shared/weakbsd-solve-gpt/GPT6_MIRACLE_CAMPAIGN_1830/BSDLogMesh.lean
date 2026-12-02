import BSDLogBridge
import MeshProof
import Mathlib
/-! An integer-mesh extraction of the actual Euler-series order from its
logarithmic derivative; does not presume rank or the BSD statement. -/
namespace GPT6MiracleLog
open Filter GPT6CampaignMesh
open scoped Topology

theorem elliptic_log_mesh_iff
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (L : ℂ → ℂ) (hL : HasseWeil.HasMeromorphicContinuation E L) :
    meromorphicOrderAt L 1 = Module.finrank ℤ E.Point ↔
      Tendsto (fun k : ℕ =>
        (mesh k - 1) * logDeriv L (mesh k))
        atTop (𝓝 ((Module.finrank ℤ E.Point : ℕ) : ℂ)) := by
  constructor
  · intro h
    exact ((elliptic_center_log_residue_iff E L hL).mp h).comp
      mesh_tendsto
  · intro ht
    have hf : meromorphicOrderAt L 1 ≠ ⊤ :=
      GPT6WeakBSD.rat_meromorphic_continuation_finite_central_order E L hL
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hf
    have hm' : meromorphicOrderAt L 1 = (m : WithTop ℤ) := hm.symm
    have hm_mesh :
        Tendsto (fun k : ℕ => (mesh k - 1) * logDeriv L (mesh k))
          atTop (𝓝 (m:ℂ)) := by
      exact (meromorphic_log_residue L (hL.1 1) m hm').comp
        mesh_tendsto
    have hc : (m:ℂ) = ((Module.finrank ℤ E.Point : ℕ) : ℂ) :=
      tendsto_nhds_unique hm_mesh ht
    have hm_int : m = (Module.finrank ℤ E.Point : ℤ) := by
      apply Int.cast_injective (α := ℂ)
      simpa only [Int.cast_natCast] using hc
    simpa [hm_int] using hm'

theorem full_weakBSD_iff_log_mesh :
    (type_of% @WeierstrassCurve.Affine.Rat.weakBSD) ↔
      ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
        ∃ (L : ℂ → ℂ), HasseWeil.HasMeromorphicContinuation E L ∧
          Tendsto (fun k : ℕ =>
            (mesh k - 1) * logDeriv L (mesh k))
            atTop (𝓝 ((Module.finrank ℤ E.Point : ℕ) : ℂ)) := by
  constructor
  · intro h E hE
    obtain ⟨L, hL, ho⟩ := h E
    exact ⟨L, hL, (elliptic_log_mesh_iff E L hL).mp ho⟩
  · intro h E hE
    obtain ⟨L, hL, hm⟩ := h E
    exact ⟨L, hL, (elliptic_log_mesh_iff E L hL).mpr hm⟩

#print axioms elliptic_log_mesh_iff
#print axioms full_weakBSD_iff_log_mesh
end GPT6MiracleLog
