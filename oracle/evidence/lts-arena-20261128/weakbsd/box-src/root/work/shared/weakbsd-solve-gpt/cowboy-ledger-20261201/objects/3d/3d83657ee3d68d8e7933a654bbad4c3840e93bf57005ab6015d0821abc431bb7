import GPTConsolidatedFinalCore
open Complex Filter
open scoped Topology
set_option maxHeartbeats 120000
set_option maxRecDepth 1200
/-! SOLVE step 19, KBK 3/5: parity + two bounds, meromorphic version. -/
#print axioms GPTConsolidated.parity_squeeze
#print axioms GPTConsolidated.no_parity_only_upper_bound
namespace GPTDoctrineRound
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have h : ∃ (L : ℂ → ℂ) (a : ℕ), HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 = a ∧ Module.finrank ℤ E.Point % 2 = a % 2 ∧
      Module.finrank ℤ E.Point ≤ a+1 ∧ a ≤ Module.finrank ℤ E.Point+1 := by
    first | solve_by_elim | exact? | aesop | (trace_state; fail "unclosed obligation")
  obtain ⟨L,a,hL,ha,hp,h1,h2⟩ := h
  have he := GPTConsolidated.parity_squeeze hp h1 h2
  exact ⟨L,hL,ha.trans (by rw [he])⟩
#print axioms whole_target
end GPTDoctrineRound
