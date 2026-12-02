import GPTConsolidatedFinalCore
open Complex Filter
open scoped Topology
set_option maxHeartbeats 120000
set_option maxRecDepth 1200
/-! SOLVE step 9, JSPACE: reversibility of Selmer comparison. -/
#print axioms GPTConsolidatedEquiv.weakBSD_iff_stabilization
#print axioms GPTConsolidatedEquiv.stabilization_from_weakBSD
#print axioms GPTConsolidatedFinite.finite_no_infinite_two_divisible
#print axioms GPTConsolidatedFinite.tower_layer_order
namespace GPTDoctrineRound
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  have h3 : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1.H3 := by
    first | solve_by_elim | exact? | aesop | (trace_state; fail "unclosed obligation")
  apply (GPTConsolidatedEquiv.weakBSD_iff_stabilization GPTConsolidatedDirect.finite_generation_all h3).mpr
  first | solve_by_elim | exact? | aesop | (trace_state; fail "unclosed obligation")
#print axioms whole_target
end GPTDoctrineRound
