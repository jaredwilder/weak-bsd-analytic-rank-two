import WholePrime
open Complex Filter
open scoped Topology
set_option maxHeartbeats 24000
set_option maxRecDepth 1000
namespace Campaign3Round09
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have hz := Campaign3Inverse.higher_zero_residue E
  have hd := Campaign3Inverse.prime_decomposition E
  apply (Campaign3Inverse.weakBSD_iff_prime_square E).mpr
  first | exact? | (trace_state; fail "unclosed mathematical obligation")
#print axioms whole_target
end Campaign3Round09
