import PrimeLog

/-! Campaign 2: 7 local half-plane agreement patched, then rank from logarithmic limit. -/
open Complex Filter
open scoped Topology
set_option maxHeartbeats 24000
set_option maxRecDepth 1000
namespace Campaign2Round09
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have h : ∃ M : ℂ → ℂ, Meromorphic M ∧ (∀ z : ℂ, 2 < z.re → M z = E.LSeries z) := by
    first | exact? | (trace_state; fail "unclosed mathematical obligation")
  obtain ⟨M,hM,hmatch⟩ := h
  obtain ⟨L,hL,ho⟩ := Campaign2.patch_from_right E M hM hmatch
  apply (Campaign2.weakBSD_iff_log_residue E).mpr
  refine ⟨L,hL,?_⟩
  first | exact? | (trace_state; fail "unclosed mathematical obligation")
#print axioms whole_target
end Campaign2Round09
