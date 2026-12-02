import PrimeLog

/-! Campaign 2: 17 retry with expanded certified environment: central germ, regularized Gamma and rank. -/
open Complex Filter
open scoped Topology
set_option maxHeartbeats 24000
set_option maxRecDepth 1000
namespace Campaign2Round21
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have h : ∃ (Λ U : ℂ → ℂ), HasseWeil.HasAnalyticContinuation E (U * Λ) ∧
      AnalyticAt ℂ Λ 1 ∧ AnalyticAt ℂ U 1 ∧ U 1 ≠ 0 ∧
      analyticOrderAt Λ 1 = Module.finrank ℤ E.Point := by
    first | exact? | (trace_state; fail "unclosed mathematical obligation")
  obtain ⟨Λ,U,hL,hΛ,hU,hu,hr⟩ := h
  refine ⟨U*Λ,hL.hasMeromorphicContinuation,?_⟩
  rw [(hL.1 1).meromorphicOrderAt_eq,analyticOrderAt_mul hU hΛ,
    hU.analyticOrderAt_eq_zero.mpr hu,zero_add,hr]
  rfl
#print axioms whole_target
end Campaign2Round21
