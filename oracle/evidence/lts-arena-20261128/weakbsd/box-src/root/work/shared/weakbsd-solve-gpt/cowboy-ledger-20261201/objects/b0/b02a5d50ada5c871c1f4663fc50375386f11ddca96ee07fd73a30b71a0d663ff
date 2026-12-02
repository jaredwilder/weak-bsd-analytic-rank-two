import WholePrime
open Complex Filter
open scoped Topology
set_option maxHeartbeats 24000
set_option maxRecDepth 1000
namespace Campaign3Round08
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have hsum := Campaign3Inverse.mangoldt_summable E
  have hprime := Campaign3Inverse.mangoldt_identity E
  apply (Campaign2.weakBSD_iff_log_residue E).mpr
  first | exact? | (trace_state; fail "unclosed mathematical obligation")
#print axioms whole_target
end Campaign3Round08
