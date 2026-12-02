import PrimeLog

/-! Campaign 2: 4 signed logarithmic residue, no analytic-continuation assumption. -/
open Complex Filter
open scoped Topology
set_option maxHeartbeats 24000
set_option maxRecDepth 1000
namespace Campaign2Round04
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  apply (Campaign2.weakBSD_iff_log_residue E).mpr
  first | exact? | (trace_state; fail "unclosed mathematical obligation")
#print axioms whole_target
end Campaign2Round04
