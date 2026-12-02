import GPTConsolidatedFinalCore
open Complex Filter
open scoped Topology
set_option maxHeartbeats 120000
set_option maxRecDepth 1200
/-! SOLVE step 17, JSPACE: central germ, regularized Gamma and rank. -/
#print axioms GPTWeakBSD.inverse_completion_entire
#print axioms GPTWeakBSD.inverse_completion_recover_regular
#print axioms GPTWeakBSD.pointwise_completion_forces_zero_nat
#print axioms GPTWeakBSD.no_pointwise_completion_of_dirichlet
namespace GPTDoctrineRound
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have h : ∃ (Λ U : ℂ → ℂ), HasseWeil.HasAnalyticContinuation E (U * Λ) ∧
      AnalyticAt ℂ Λ 1 ∧ AnalyticAt ℂ U 1 ∧ U 1 ≠ 0 ∧
      analyticOrderAt Λ 1 = Module.finrank ℤ E.Point := by
    first | solve_by_elim | exact? | aesop | (trace_state; fail "unclosed obligation")
  obtain ⟨Λ,U,hL,hΛ,hU,hu,hr⟩ := h
  refine ⟨U*Λ,hL.hasMeromorphicContinuation,?_⟩
  rw [(hL.1 1).meromorphicOrderAt_eq,analyticOrderAt_mul hU hΛ,
    hU.analyticOrderAt_eq_zero.mpr hu,zero_add,hr]
  rfl
#print axioms whole_target
end GPTDoctrineRound
