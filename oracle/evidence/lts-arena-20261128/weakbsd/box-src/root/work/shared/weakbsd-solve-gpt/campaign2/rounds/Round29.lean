import PrimeLog

/-! Campaign 2: 21 final integrated corrected prime-power residue certificate. -/
open Complex Filter
open scoped Topology
set_option maxHeartbeats 24000
set_option maxRecDepth 1000
namespace Campaign2Round29
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  have h : Campaign2.CorrectedPrimeResidueLaw := by
    intro E hE
    first | exact? | (trace_state; fail "unclosed mathematical obligation")
  exact Campaign2.whole_iff_corrected_prime_residue.mpr h
#print axioms whole_target
end Campaign2Round29
