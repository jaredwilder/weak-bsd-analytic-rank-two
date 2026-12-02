import GPTConsolidatedFinalCore
open Complex Filter
open scoped Topology
set_option maxHeartbeats 120000
set_option maxRecDepth 1200
/-! SOLVE step 10, THINK BIGGER: modularity and central rank after audited convergence. -/
#print axioms GPTConsolidatedFinal.absolute_convergence_all
#print axioms GPTConsolidatedFinal.whole_from_modularity_rank
#print axioms GPTConsolidatedAnalytic.continuation_of_modularity
namespace GPTDoctrineRound
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  apply GPTConsolidatedFinal.whole_from_modularity_rank
  all_goals first | solve_by_elim | exact? | aesop | (trace_state; fail "unclosed obligation")
#print axioms whole_target
end GPTDoctrineRound
