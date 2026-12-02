import PrimeLog

/-! Campaign 2: 8 retry with expanded certified environment: first-layer Sha certificate. -/
open Complex Filter
open scoped Topology
set_option maxHeartbeats 24000
set_option maxRecDepth 1000
namespace Campaign2Round10
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  apply GPTConsolidated.whole_from_small_sha_two GPTConsolidatedDirect.finite_generation_all
  all_goals first | exact? | (trace_state; fail "unclosed mathematical obligation")
#print axioms whole_target
end Campaign2Round10
