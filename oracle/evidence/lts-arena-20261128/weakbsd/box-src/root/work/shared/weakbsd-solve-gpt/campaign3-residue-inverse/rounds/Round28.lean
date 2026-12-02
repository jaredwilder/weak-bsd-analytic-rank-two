import WholePrime
open Complex Filter
open scoped Topology
set_option maxHeartbeats 24000
set_option maxRecDepth 1000
namespace Campaign3Round28
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  apply Campaign3Inverse.whole_iff_prime_square.mpr
  intro E hE
  have hc : ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L := by
    first | exact? | (trace_state; fail "unclosed mathematical obligation")
  obtain ⟨L,hL⟩ := hc
  refine ⟨L,hL,?_⟩
  first | exact? | (trace_state; fail "unclosed mathematical obligation")
#print axioms whole_target
end Campaign3Round28
