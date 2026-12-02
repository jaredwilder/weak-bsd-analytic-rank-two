import PrimeLog

/-! Campaign 2: 2 torsion-free dyadic rank and sparse logarithmic residue. -/
open Complex Filter
open scoped Topology
set_option maxHeartbeats 24000
set_option maxRecDepth 1000
namespace Campaign2Round02
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  apply Campaign2.whole_iff_arithmetic_residue.mpr
  intro E hE
  first | exact? | (trace_state; fail "unclosed mathematical obligation")
#print axioms whole_target
end Campaign2Round02
