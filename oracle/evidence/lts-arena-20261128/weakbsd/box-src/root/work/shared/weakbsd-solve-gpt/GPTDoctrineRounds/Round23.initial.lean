import GPTConsolidatedFinalCore
open Complex Filter
open scoped Topology
set_option maxHeartbeats 120000
set_option maxRecDepth 1200
/-! SOLVE step 19, KBK 1/5: complete direct route using matching forms. -/
#print axioms GPTConsolidatedAnalytic.whole_from_modularity_and_rank
#print axioms GPTConsolidatedFinal.absolute_convergence_all
namespace GPTDoctrineRound
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  apply GPTConsolidatedAnalytic.whole_from_modularity_and_rank GPTConsolidatedFinal.absolute_convergence_all
  all_goals first | solve_by_elim | exact? | aesop | (trace_state; fail "unclosed obligation")
#print axioms whole_target
end GPTDoctrineRound
