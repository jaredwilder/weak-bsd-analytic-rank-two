import LogResidue
import GPT6Step02FullAnalyticBridge
import Mathlib
/-! Genuine universal elliptic log-residue characterization.
The L-series continuation and equality of its log residue with the Mordell-Weil
rank remain nontrivial; this is an iff, not an unconditional solution. -/
namespace GPT6MiracleLog
open Filter
open scoped Topology

theorem elliptic_center_log_residue_iff
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (L : ℂ → ℂ) (hL : HasseWeil.HasMeromorphicContinuation E L) :
    meromorphicOrderAt L 1 = Module.finrank ℤ E.Point ↔
      Tendsto (fun z : ℂ => (z-1) * logDeriv L z)
        (𝓝[≠] (1:ℂ)) (𝓝 ((Module.finrank ℤ E.Point : ℕ) : ℂ)) := by
  have hf : meromorphicOrderAt L 1 ≠ ⊤ :=
    GPT6WeakBSD.rat_meromorphic_continuation_finite_central_order E L hL
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hf
  have hm' : meromorphicOrderAt L 1 = (m : WithTop ℤ) := hm.symm
  have ht := meromorphic_log_residue L (hL.1 1) m hm'
  constructor
  · intro he
    have hc : (m : WithTop ℤ) =
      ((Module.finrank ℤ E.Point : ℕ) : WithTop ℤ) := by
      exact hm ▸ he
    have hm_int : m = (Module.finrank ℤ E.Point : ℤ) :=
      WithTop.coe_inj.mp hc
    simpa [hm_int] using ht
  · intro hr
    have hc : (m : ℂ) = ((Module.finrank ℤ E.Point : ℕ) : ℂ) :=
      tendsto_nhds_unique ht hr
    have hm_int : m = (Module.finrank ℤ E.Point : ℤ) := by
      apply Int.cast_injective (α := ℂ)
      simpa only [Int.cast_natCast] using hc
    simpa [hm_int] using hm'

theorem full_weakBSD_iff_logarithmic_residue :
    (type_of% @WeierstrassCurve.Affine.Rat.weakBSD) ↔
      ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
        ∃ (L : ℂ → ℂ), HasseWeil.HasMeromorphicContinuation E L ∧
          Tendsto (fun z : ℂ => (z-1) * logDeriv L z)
            (𝓝[≠] (1:ℂ))
            (𝓝 ((Module.finrank ℤ E.Point : ℕ) : ℂ)) := by
  constructor
  · intro h E hE
    obtain ⟨L, hL, ho⟩ := h E
    exact ⟨L, hL, (elliptic_center_log_residue_iff E L hL).mp ho⟩
  · intro h E hE
    obtain ⟨L, hL, hres⟩ := h E
    exact ⟨L, hL, (elliptic_center_log_residue_iff E L hL).mpr hres⟩

#print axioms elliptic_center_log_residue_iff
#print axioms full_weakBSD_iff_logarithmic_residue
end GPT6MiracleLog
