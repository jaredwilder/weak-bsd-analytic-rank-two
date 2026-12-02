import PrimeLog

/-! Campaign 2: 19 retry with expanded certified environment: joint modularity and direct descent. -/
open Complex Filter
open scoped Topology
set_option maxHeartbeats 24000
set_option maxRecDepth 1000
namespace Campaign2Round27
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  have hm : GPTConsolidatedAnalytic.ModularityBridge := by
    first | exact? | (trace_state; fail "unclosed mathematical obligation")
  intro E hE
  haveI := GPTConsolidatedDirect.finite_generation_all E
  obtain ⟨L,hL⟩ := GPTConsolidatedFinal.continuation_from_matching_forms hm E
  have h : ∃ a : ℕ, meromorphicOrderAt L 1 = a ∧ GPTConsolidatedDirect.freeDescent E.Point 2 = 2^a := by
    first | exact? | (trace_state; fail "unclosed mathematical obligation")
  obtain ⟨a,ha,hd⟩ := h
  exact GPTConsolidatedDirect.weakBSD_of_direct_descent E L hL.hasMeromorphicContinuation a ha hd
#print axioms whole_target
end Campaign2Round27
