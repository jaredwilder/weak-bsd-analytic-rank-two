import PrimeLog

/-! Campaign 2: 18 retry with expanded certified environment: rank zero/one/high split without Sha. -/
open Complex Filter
open scoped Topology
set_option maxHeartbeats 24000
set_option maxRecDepth 1000
namespace Campaign2Round22
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have h : ∃ (L : ℂ → ℂ) (a : ℕ), HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 = a := by
    first | exact? | (trace_state; fail "unclosed mathematical obligation")
  obtain ⟨L,a,hL,ha⟩ := h
  have hr : Module.finrank ℤ E.Point = a := by
    by_cases h0 : a = 0
    · subst a
      first | exact? | (trace_state; fail "unclosed mathematical obligation")
    · by_cases h1 : a = 1
      · subst a
        first | exact? | (trace_state; fail "unclosed mathematical obligation")
      · have hh : 2 ≤ a := by omega
        first | exact? | (trace_state; fail "unclosed mathematical obligation")
  exact ⟨L,hL,ha.trans (by rw [hr])⟩
#print axioms whole_target
end Campaign2Round22
