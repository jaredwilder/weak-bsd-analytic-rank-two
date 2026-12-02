import GPTConsolidatedFinalCore
open Complex Filter
open scoped Topology
set_option maxHeartbeats 120000
set_option maxRecDepth 1200
/-! SOLVE step 7, KBK 3/3: parity amplifies growth to four. -/
#print axioms GPTConsolidated.whole_from_parity_four_test
#print axioms GPTConsolidatedParity.rank_eq_from_parity_growth
#print axioms GPTConsolidatedParity.one_dimensional_growth_passes
#print axioms GPTConsolidatedParity.two_dimensional_growth_fails
namespace GPTDoctrineRound
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  apply GPTConsolidated.whole_from_parity_four_test GPTConsolidatedDirect.finite_generation_all
  all_goals first | solve_by_elim | exact? | aesop | (trace_state; fail "unclosed obligation")
#print axioms whole_target
end GPTDoctrineRound
