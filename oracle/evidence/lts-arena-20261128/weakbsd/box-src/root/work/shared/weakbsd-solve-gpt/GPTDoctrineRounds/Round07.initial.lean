import GPTConsolidatedFinalCore
open Complex Filter
open scoped Topology
set_option maxHeartbeats 120000
set_option maxRecDepth 1200
/-! SOLVE step 7, KBK 1/3: instrument: two-sided growth. -/
#print axioms GPTConsolidated.exponent_le_of_eventual_domination
#print axioms GPTConsolidated.exponent_eq_of_comparable_growth
namespace GPTDoctrineRound
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have h : ∃ (L : ℂ → ℂ) (a C₀ D₀ N : ℕ),
      HasseWeil.HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1 = a ∧
      (∀ n ≥ N, 2^(Module.finrank ℤ E.Point*n) ≤ C₀*2^(a*n)) ∧
      (∀ n ≥ N, 2^(a*n) ≤ D₀*2^(Module.finrank ℤ E.Point*n)) := by
    first | solve_by_elim | exact? | aesop | (trace_state; fail "unclosed obligation")
  obtain ⟨L,a,C₀,D₀,N,hL,ha,h1,h2⟩ := h
  have he := GPTConsolidated.exponent_eq_of_comparable_growth h1 h2
  exact ⟨L,hL,ha.trans (by rw [he])⟩
#print axioms whole_target
end GPTDoctrineRound
