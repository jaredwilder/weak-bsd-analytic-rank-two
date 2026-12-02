import GPTConsolidatedFinalCore
open Complex Filter
open scoped Topology
set_option maxHeartbeats 120000
set_option maxRecDepth 1200
/-! SOLVE step 6, THINK BIGGER: finite-level dyadic alternative. -/
#print axioms GPTConsolidated.whole_from_dyadic_test
#print axioms GPTConsolidated.sha_growth_lower
namespace GPTDoctrineRound
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  apply GPTConsolidated.whole_from_dyadic_test GPTConsolidatedDirect.finite_generation_all
  all_goals first | solve_by_elim | exact? | aesop | (trace_state; fail "unclosed obligation")
#print axioms whole_target
end GPTDoctrineRound
