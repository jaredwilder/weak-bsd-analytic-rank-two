import GPTConsolidatedFinalCore
open Complex Filter
open scoped Topology
set_option maxHeartbeats 120000
set_option maxRecDepth 1200
/-! SOLVE step 18, THINK BIGGER: rank zero/one/high split without Sha. -/
#print axioms GPTConsolidatedDirect.finite_generation_all
#print axioms GPTConsolidatedFinal.absolute_convergence_all
namespace GPTDoctrineRound
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have h : ∃ (L : ℂ → ℂ) (a : ℕ), HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 = a := by
    first | solve_by_elim | exact? | aesop | (trace_state; fail "unclosed obligation")
  obtain ⟨L,a,hL,ha⟩ := h
  have hr : Module.finrank ℤ E.Point = a := by
    by_cases h0 : a = 0
    · subst a
      first | solve_by_elim | exact? | aesop | (trace_state; fail "unclosed obligation")
    · by_cases h1 : a = 1
      · subst a
        first | solve_by_elim | exact? | aesop | (trace_state; fail "unclosed obligation")
      · have hh : 2 ≤ a := by omega
        first | solve_by_elim | exact? | aesop | (trace_state; fail "unclosed obligation")
  exact ⟨L,hL,ha.trans (by rw [hr])⟩
#print axioms whole_target
end GPTDoctrineRound
