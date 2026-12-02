import PrimeLog

/-! Campaign 2: 16 retry with expanded certified environment: rank lower and upper inequalities. -/
open Complex Filter
open scoped Topology
set_option maxHeartbeats 24000
set_option maxRecDepth 1000
namespace Campaign2Round20
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have h : ∃ (L : ℂ → ℂ) (a : ℕ), HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 = a ∧ Module.finrank ℤ E.Point ≤ a ∧
      a ≤ Module.finrank ℤ E.Point := by
    first | exact? | (trace_state; fail "unclosed mathematical obligation")
  obtain ⟨L,a,hL,ha,h1,h2⟩ := h
  exact ⟨L,hL,ha.trans (by rw [le_antisymm h1 h2])⟩
#print axioms whole_target
end Campaign2Round20
