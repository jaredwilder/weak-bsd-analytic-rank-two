import GPTConsolidatedFinalCore
open Complex Filter
open scoped Topology
set_option maxHeartbeats 120000
set_option maxRecDepth 1200
/-! SOLVE step 7, KBK 2/3: parity-squeezed Taylor jet. -/
#print axioms GPTConsolidated.parity_squeeze
#print axioms GPTConsolidated.rank_from_parity_jet
#print axioms GPTConsolidated.no_parity_only_upper_bound
namespace GPTDoctrineRound
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have h : ∃ (L : ℂ → ℂ) (a : ℕ), HasseWeil.HasAnalyticContinuation E L ∧
      analyticOrderAt L 1 = a ∧ Module.finrank ℤ E.Point % 2 = a % 2 ∧
      Module.finrank ℤ E.Point ≤ a+1 ∧ a ≤ Module.finrank ℤ E.Point+1 := by
    first | solve_by_elim | exact? | aesop | (trace_state; fail "unclosed obligation")
  obtain ⟨L,a,hL,ha,hp,hl,hu⟩ := h
  exact GPTConsolidated.rank_from_parity_jet E L hL a ha hp hl hu
#print axioms whole_target
end GPTDoctrineRound
