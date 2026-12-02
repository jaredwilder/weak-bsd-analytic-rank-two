import GPTConsolidatedFinalCore
open Complex Filter
open scoped Topology
set_option maxHeartbeats 120000
set_option maxRecDepth 1200
/-! SOLVE step 4, THINK BIGGER: R4 continuation and rank. -/
#print axioms GPTConsolidatedDirect.finite_generation_all
#print axioms GPTConsolidatedFinal.absolute_convergence_all
namespace GPTDoctrineRound
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  apply OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R4.main GPTConsolidatedDirect.finite_generation_all
  all_goals first | solve_by_elim | exact? | aesop | (trace_state; fail "unclosed obligation")
#print axioms whole_target
end GPTDoctrineRound
