import PrimeLog

/-! Campaign 2: 11 retry with expanded certified environment: strong BSD route, audit all dependencies. -/
open Complex Filter
open scoped Topology
set_option maxHeartbeats 24000
set_option maxRecDepth 1000
namespace Campaign2Round13
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have hs : WeierstrassCurve.Affine.NumberField.StrongBSD E := by
    first | exact? | (trace_state; fail "unclosed mathematical obligation")
  exact hs.weakBSD
#print axioms whole_target
end Campaign2Round13
