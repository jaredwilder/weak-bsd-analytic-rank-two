import BSDLogBridge
import Mathlib
/-! Genuine uniqueness: one cannot spoof the elliptic L-series central
logarithmic residue by choosing a different meromorphic continuation. -/
namespace GPT6MiracleLog
open Filter
open scoped Topology

theorem elliptic_log_germ_unique
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (L M : ℂ → ℂ)
    (hL : HasseWeil.HasMeromorphicContinuation E L)
    (hM : HasseWeil.HasMeromorphicContinuation E M) :
    logDeriv L =ᶠ[𝓝[≠] (1:ℂ)] logDeriv M := by
  exact logDeriv_congr_nhdsNE (hL.unique hM 1)

theorem elliptic_log_residue_invariant
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (L M : ℂ → ℂ)
    (hL : HasseWeil.HasMeromorphicContinuation E L)
    (hM : HasseWeil.HasMeromorphicContinuation E M)
    (a : ℂ) :
    Tendsto (fun z : ℂ => (z-1)*logDeriv L z)
      (𝓝[≠] (1:ℂ)) (𝓝 a) ↔
    Tendsto (fun z : ℂ => (z-1)*logDeriv M z)
      (𝓝[≠] (1:ℂ)) (𝓝 a) := by
  have he := elliptic_log_germ_unique E L M hL hM
  have he' :
      (fun z : ℂ => (z-1)*logDeriv L z)
        =ᶠ[𝓝[≠] (1:ℂ)]
      (fun z : ℂ => (z-1)*logDeriv M z) := by
    filter_upwards [he] with z hz
    simp [hz]
  exact tendsto_congr' he'

#print axioms elliptic_log_germ_unique
#print axioms elliptic_log_residue_invariant
end GPT6MiracleLog
