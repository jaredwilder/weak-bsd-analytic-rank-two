import GPTConsolidatedFinalCore
open Complex Filter
open scoped Topology
set_option maxHeartbeats 120000
set_option maxRecDepth 1200
/-! SOLVE step 8, THINK BIGGER: first-layer Sha certificate. -/
#print axioms GPTConsolidated.whole_from_small_sha_two
#print axioms GPTConsolidatedTorsion.layer_card_bound
#print axioms GPTConsolidatedTorsion.small_first_layer_four_test
namespace GPTDoctrineRound
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  apply GPTConsolidated.whole_from_small_sha_two GPTConsolidatedDirect.finite_generation_all
  all_goals first | solve_by_elim | exact? | aesop | (trace_state; fail "unclosed obligation")
#print axioms whole_target
end GPTDoctrineRound
