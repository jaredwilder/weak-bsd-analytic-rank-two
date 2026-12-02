import WholePrime
open Complex Filter
open scoped Topology
set_option maxHeartbeats 24000
set_option maxRecDepth 1000
namespace Campaign3Round03
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have hc : ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L := by
    first | exact? | (trace_state; fail "unclosed mathematical obligation")
  obtain ⟨L,hL⟩ := hc
  obtain ⟨n,hn⟩ := Campaign2.finite_meromorphic_order_all E L hL
  have hres := Campaign3Inverse.continued_prime_square_residue E L hL n hn
  have hr : n = (Module.finrank ℤ E.Point : ℤ) := by
    first | exact? | (trace_state; fail "unclosed mathematical obligation")
  refine ⟨L,hL,?_⟩
  rw [hn,hr]
  rfl
#print axioms whole_target
end Campaign3Round03
