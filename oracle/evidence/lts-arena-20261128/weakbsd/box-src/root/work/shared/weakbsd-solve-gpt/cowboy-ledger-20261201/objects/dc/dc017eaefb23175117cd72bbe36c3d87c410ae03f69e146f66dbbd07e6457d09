import WholePrime
open Complex Filter
open scoped Topology
set_option maxHeartbeats 24000
set_option maxRecDepth 1000
namespace Campaign3Round18
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have hI := Campaign3Inverse.global_inverse E
  have hroot := Campaign3Inverse.elliptic_roots E
  have hbound := Campaign3Inverse.sharp_mangoldt E
  apply (Campaign3Inverse.weakBSD_iff_prime_square E).mpr
  first | exact? | (trace_state; fail "unclosed mathematical obligation")
#print axioms whole_target
end Campaign3Round18
