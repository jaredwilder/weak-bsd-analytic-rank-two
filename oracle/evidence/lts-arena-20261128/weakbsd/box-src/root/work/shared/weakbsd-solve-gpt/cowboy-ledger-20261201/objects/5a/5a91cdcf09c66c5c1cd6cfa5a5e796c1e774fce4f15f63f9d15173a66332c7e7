import PrimeLog

/-! Campaign 2: 7 global meromorphic continuation and nonzero normalization, residue comparison. -/
open Complex Filter
open scoped Topology
set_option maxHeartbeats 24000
set_option maxRecDepth 1000
namespace Campaign2Round08
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have h : ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L := by
    first | exact? | (trace_state; fail "unclosed mathematical obligation")
  obtain ⟨L,hL⟩ := h
  obtain ⟨n,hn⟩ := Campaign2.finite_meromorphic_order_all E L hL
  apply Campaign2.close_from_log_residue E L hL n hn
  first | exact? | (trace_state; fail "unclosed mathematical obligation")
#print axioms whole_target
end Campaign2Round08
