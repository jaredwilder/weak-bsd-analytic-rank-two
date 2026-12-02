import GPTConsolidatedFinalCore
open Complex Filter
open scoped Topology
set_option maxHeartbeats 120000
set_option maxRecDepth 1200
/-! SOLVE step 5, JSPACE: exact Selmer growth and stationary Sha. -/
#print axioms GPTConsolidated.growth_rank_le
#print axioms GPTConsolidated.growth_rank_eq_iff_stabilization
#print axioms GPTConsolidated.rank_eq_of_shifted_dyadic_test
#print axioms GPTConsolidated.dyadic_test_of_bounded
#print axioms GPTConsolidated.torsion_card_mono_succ
namespace GPTDoctrineRound
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  apply OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1.main GPTConsolidatedDirect.finite_generation_all
  all_goals first | solve_by_elim | exact? | aesop | (trace_state; fail "unclosed obligation")
#print axioms whole_target
end GPTDoctrineRound
