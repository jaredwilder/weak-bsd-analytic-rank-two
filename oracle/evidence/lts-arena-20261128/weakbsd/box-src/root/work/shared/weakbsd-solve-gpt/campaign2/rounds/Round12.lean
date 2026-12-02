import PrimeLog

/-! Campaign 2: 10 verified modularity followed by residue, not Taylor jet. -/
open Complex Filter
open scoped Topology
set_option maxHeartbeats 24000
set_option maxRecDepth 1000
namespace Campaign2Round12
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  have hm : GPTConsolidatedAnalytic.ModularityBridge := by
    first | exact? | (trace_state; fail "unclosed mathematical obligation")
  intro E hE
  obtain ⟨L,hL⟩ := GPTConsolidatedFinal.continuation_from_matching_forms hm E
  apply (Campaign2.weakBSD_iff_log_residue E).mpr
  refine ⟨L,hL.hasMeromorphicContinuation,?_⟩
  first | exact? | (trace_state; fail "unclosed mathematical obligation")
#print axioms whole_target
end Campaign2Round12
