import PrimeLog

/-! Campaign 2: 15 finite meromorphic order and arithmetic band after explicit rank count. -/
open Complex Filter
open scoped Topology
set_option maxHeartbeats 24000
set_option maxRecDepth 1000
namespace Campaign2Round19
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have hr := Campaign2.dyadicRank_eq E
  have h : ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧
      Tendsto (fun z : ℂ ↦ (z-1)*logDeriv L z) (𝓝[≠] 1) (𝓝 (Campaign2.dyadicRank E:ℂ)) := by
    first | exact? | (trace_state; fail "unclosed mathematical obligation")
  apply (Campaign2.weakBSD_iff_log_residue E).mpr
  rw [hr] at h
  exact h
#print axioms whole_target
end Campaign2Round19
