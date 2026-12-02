import GPTConsolidatedFinalCore
open Complex Filter
open scoped Topology
set_option maxHeartbeats 120000
set_option maxRecDepth 1200
/-! SOLVE step 21, WINNER: final exact target, audited strongest direct route. -/
#print axioms GPTConsolidatedDirect.finite_generation_all
#print axioms GPTConsolidatedFinal.absolute_convergence_all
#print axioms GPTConsolidatedFinal.whole_from_modularity_rank
#print axioms GPTConsolidatedDirect.whole_iff_direct_descent_law
namespace GPTDoctrineRound
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  have hm : GPTConsolidatedAnalytic.ModularityBridge := by
    first | solve_by_elim | exact? | aesop | (trace_state; fail "unclosed obligation")
  have hr : GPTConsolidatedAnalytic.CentralRankLaw := by
    first | solve_by_elim | exact? | aesop | (trace_state; fail "unclosed obligation")
  exact GPTConsolidatedFinal.whole_from_modularity_rank hm hr
#print axioms whole_target
end GPTDoctrineRound
