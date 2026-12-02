import WholePrime
open Complex Filter
open scoped Topology
set_option maxHeartbeats 24000
set_option maxRecDepth 1000

namespace Campaign3Round29
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  have h : Campaign3Inverse.PrimeSquareLaw := by
    intro E hE
    first | exact? | (trace_state; fail "unclosed mathematical obligation")
  exact Campaign3Inverse.whole_iff_prime_square.mpr h
#print axioms whole_target
end Campaign3Round29
