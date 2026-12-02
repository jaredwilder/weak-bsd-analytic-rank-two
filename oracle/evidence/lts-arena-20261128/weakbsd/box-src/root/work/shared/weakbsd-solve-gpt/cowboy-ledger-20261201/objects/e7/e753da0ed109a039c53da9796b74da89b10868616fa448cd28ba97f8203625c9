import GPTConsolidatedFinalCore
open Complex Filter
open scoped Topology
set_option maxHeartbeats 120000
set_option maxRecDepth 1200
/-! SOLVE step 20, THINK BIGGER: direct vanishing and nonvanishing split. -/
#print axioms GPTConsolidatedFinal.absolute_convergence_all
#print axioms GPTWeakBSD.close_from_jet
namespace GPTDoctrineRound
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  have hm : GPTConsolidatedAnalytic.ModularityBridge := by
    first | solve_by_elim | exact? | aesop | (trace_state; fail "unclosed obligation")
  intro E hE
  obtain ⟨L,hL⟩ := GPTConsolidatedFinal.continuation_from_matching_forms hm E
  apply GPTWeakBSD.close_from_jet E L hL
  all_goals first | solve_by_elim | exact? | aesop | (trace_state; fail "unclosed obligation")
#print axioms whole_target
end GPTDoctrineRound
