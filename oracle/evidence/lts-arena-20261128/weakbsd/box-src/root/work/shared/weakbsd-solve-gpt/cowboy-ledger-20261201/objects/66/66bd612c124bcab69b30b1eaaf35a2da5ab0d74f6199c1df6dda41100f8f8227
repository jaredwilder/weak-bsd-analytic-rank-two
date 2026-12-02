import GPTConsolidatedFinalCore
open Complex Filter
open scoped Topology
set_option maxHeartbeats 120000
set_option maxRecDepth 1200
/-! SOLVE step 2, THINK BIGGER: direct torsion-free finite descent. -/
#print axioms GPTConsolidatedDirect.whole_iff_direct_descent_law
#print axioms GPTConsolidatedDirect.finite_generation_all
namespace GPTDoctrineRound
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  apply (GPTConsolidatedDirect.whole_iff_direct_descent_law).mpr
  intro E hE
  first | solve_by_elim | exact? | aesop | (trace_state; fail "unclosed obligation")
#print axioms whole_target
end GPTDoctrineRound
