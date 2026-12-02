import GPTConsolidatedFinalCore
open Complex Filter
open scoped Topology
set_option maxHeartbeats 120000
set_option maxRecDepth 1200
/-! SOLVE step 19, KBK 5/5: joint modularity and direct descent. -/
#print axioms GPTConsolidatedFinal.continuation_from_matching_forms
#print axioms GPTConsolidatedDirect.weakBSD_of_direct_descent
namespace GPTDoctrineRound
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  have hm : GPTConsolidatedAnalytic.ModularityBridge := by
    first | solve_by_elim | exact? | aesop | (trace_state; fail "unclosed obligation")
  intro E hE
  haveI := GPTConsolidatedDirect.finite_generation_all E
  obtain ⟨L,hL⟩ := GPTConsolidatedFinal.continuation_from_matching_forms hm E
  have h : ∃ a : ℕ, meromorphicOrderAt L 1 = a ∧ GPTConsolidatedDirect.freeDescent E.Point 2 = 2^a := by
    first | solve_by_elim | exact? | aesop | (trace_state; fail "unclosed obligation")
  obtain ⟨a,ha,hd⟩ := h
  exact GPTConsolidatedDirect.weakBSD_of_direct_descent E L hL.hasMeromorphicContinuation a ha hd
#print axioms whole_target
end GPTDoctrineRound
