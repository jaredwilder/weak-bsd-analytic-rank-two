import PrimeLog

/-! Campaign 2: 19 original exact central rank with meromorphic finite order. -/
open Complex Filter
open scoped Topology
set_option maxHeartbeats 24000
set_option maxRecDepth 1000
namespace Campaign2Round26
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have hc : ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L := by
    first | exact? | (trace_state; fail "unclosed mathematical obligation")
  obtain ⟨L,hL⟩ := hc
  obtain ⟨n,hn⟩ := Campaign2.finite_meromorphic_order_all E L hL
  have hr : n = (Module.finrank ℤ E.Point : ℤ) := by
    first | exact? | (trace_state; fail "unclosed mathematical obligation")
  refine ⟨L,hL,?_⟩
  rw [hn,hr]
  rfl
#print axioms whole_target
end Campaign2Round26
