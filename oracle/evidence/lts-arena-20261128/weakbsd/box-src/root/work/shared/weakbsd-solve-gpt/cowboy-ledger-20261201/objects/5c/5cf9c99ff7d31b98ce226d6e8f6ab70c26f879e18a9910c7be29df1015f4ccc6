import PrimeLog

/-! Campaign 2: 19 retry with expanded certified environment: parity + two bounds, meromorphic version. -/
open Complex Filter
open scoped Topology
set_option maxHeartbeats 24000
set_option maxRecDepth 1000
namespace Campaign2Round25
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have h : ∃ (L : ℂ → ℂ) (a : ℕ), HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 = a ∧ Module.finrank ℤ E.Point % 2 = a % 2 ∧
      Module.finrank ℤ E.Point ≤ a+1 ∧ a ≤ Module.finrank ℤ E.Point+1 := by
    first | exact? | (trace_state; fail "unclosed mathematical obligation")
  obtain ⟨L,a,hL,ha,hp,h1,h2⟩ := h
  have he := GPTConsolidated.parity_squeeze hp h1 h2
  exact ⟨L,hL,ha.trans (by rw [he])⟩
#print axioms whole_target
end Campaign2Round25
