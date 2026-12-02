import GPTConsolidatedFinalCore
open Complex Filter
open scoped Topology
set_option maxHeartbeats 120000
set_option maxRecDepth 1200
/-! SOLVE step 11, IMPOSSIBLE: strong BSD route, audit all dependencies. -/
#print axioms GPTWeakBSD.no_pointwise_completion_of_dirichlet
#print axioms GPTWeakBSD.inverse_completion_entire
#print axioms GPTConsolidatedEquiv.weakBSD_iff_stabilization
namespace GPTDoctrineRound
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have hs : WeierstrassCurve.Affine.NumberField.StrongBSD E := by
    first | solve_by_elim | exact? | aesop | (trace_state; fail "unclosed obligation")
  exact hs.weakBSD
#print axioms whole_target
end GPTDoctrineRound
