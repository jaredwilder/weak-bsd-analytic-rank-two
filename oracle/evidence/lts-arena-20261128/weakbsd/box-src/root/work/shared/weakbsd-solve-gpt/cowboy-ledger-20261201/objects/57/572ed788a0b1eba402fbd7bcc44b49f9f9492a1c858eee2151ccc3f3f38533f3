import GPTConsolidatedFinalCore
open Complex Filter
open scoped Topology
set_option maxHeartbeats 120000
set_option maxRecDepth 1200
/-! SOLVE step 13, KBK 2/3: direct central order via modular forms. -/
#print axioms GPTConsolidatedAnalytic.hecke_eq_dirichlet_of_two_lt
#print axioms GPTConsolidatedAnalytic.eq_LSeries_of_summable
#print axioms GPTConsolidatedFinal.continuation_from_matching_forms
namespace GPTDoctrineRound
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  have hm : GPTConsolidatedAnalytic.ModularityBridge := by
    first | solve_by_elim | exact? | aesop | (trace_state; fail "unclosed obligation")
  intro E hE
  obtain ⟨L,hL⟩ := GPTConsolidatedFinal.continuation_from_matching_forms hm E
  refine ⟨L,hL.hasMeromorphicContinuation,?_⟩
  have hr : analyticOrderAt L 1 = Module.finrank ℤ E.Point := by
    first | solve_by_elim | exact? | aesop | (trace_state; fail "unclosed obligation")
  rw [(hL.1 1).meromorphicOrderAt_eq,hr]
  rfl
#print axioms whole_target
end GPTDoctrineRound
