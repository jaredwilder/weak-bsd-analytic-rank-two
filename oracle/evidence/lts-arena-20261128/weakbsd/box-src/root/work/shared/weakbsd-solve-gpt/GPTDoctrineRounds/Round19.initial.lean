import GPTConsolidatedFinalCore
open Complex Filter
open scoped Topology
set_option maxHeartbeats 120000
set_option maxRecDepth 1200
/-! SOLVE step 15, JSPACE: analytic order finite; then arithmetic comparison. -/
#print axioms GPTConsolidatedFinal.absolute_convergence_all
#print axioms GPTConsolidatedDirect.weakBSD_iff_direct_descent
#print axioms GPTWeakBSD.inverse_completion_recover_regular
#print axioms GPTWeakBSD.no_strong_fe_pair_pointwise
namespace GPTDoctrineRound
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have hc : ∃ (L : ℂ → ℂ) (a : ℕ), HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 = a := by
    first | solve_by_elim | exact? | aesop | (trace_state; fail "unclosed obligation")
  obtain ⟨L,a,hL,ha⟩ := hc
  haveI := GPTConsolidatedDirect.finite_generation_all E
  have h : GPTConsolidatedDirect.freeDescent E.Point 2 = 2^a := by
    first | solve_by_elim | exact? | aesop | (trace_state; fail "unclosed obligation")
  exact GPTConsolidatedDirect.weakBSD_of_direct_descent E L hL a ha h
#print axioms whole_target
end GPTDoctrineRound
