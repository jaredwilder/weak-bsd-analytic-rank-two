import Mathlib
import FormalConjectures.Millennium.BSD

/-!
# GAP-R2 analytic half, general (/solve 2026-12-02, Claude Opus 5.5)

The rank-2 template for EVERY curve over Q: a sign +1 completed L-function (Λ(2 - s) = Λ(s)) kills
L'(1) for free, so analytic order exactly 2 = EXACT L(1) = 0 (for E34: the twisted level-32 modular-symbol
identity, sum 0) + Λ''(1) ≠ 0 (an interval certificate).
-/

open Complex

namespace R2A

/-- An even function about 1 has zero derivative at 1. -/
theorem deriv_eq_zero_of_symm {f : ℂ → ℂ} (hf : DifferentiableAt ℂ f 1)
    (hsym : ∀ s, f (2 - s) = f s) : deriv f 1 = 0 := by
  have hcomp : HasDerivAt (fun s => f (2 - s)) (deriv f 1 * (-1)) 1 := by
    have h1 : HasDerivAt (fun s : ℂ => 2 - s) (-1) 1 := by
      simpa using (hasDerivAt_id (1 : ℂ)).const_sub 2
    have h2 : HasDerivAt f (deriv f 1) ((fun s : ℂ => 2 - s) 1) := by
      have : (fun s : ℂ => 2 - s) 1 = 1 := by norm_num
      rw [this]; exact hf.hasDerivAt
    exact h2.comp 1 h1
  have hfun : (fun s => f (2 - s)) = f := funext hsym
  rw [hfun] at hcomp
  have := hcomp.unique hf.hasDerivAt
  linear_combination -this / 2

/-- Order exactly 2 at the centre for an even analytic function. -/
theorem order_two_of_symm {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 1) (hsym : ∀ s, f (2 - s) = f s)
    (h0 : f 1 = 0) (h2 : iteratedDeriv 2 f 1 ≠ 0) : analyticOrderAt f 1 = (2 : ℕ) := by
  rw [analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hf]
  refine ⟨fun j hj => ?_, h2⟩
  interval_cases j
  · simpa using h0
  · rw [iteratedDeriv_one]; exact deriv_eq_zero_of_symm hf.differentiableAt hsym

/-- **Rank-2 weak BSD template, every curve over Q.** -/
theorem weakBSD_rank_two_template (E : WeierstrassCurve.Affine ℚ) (L Λ G : ℂ → ℂ)
    (hc : HasseWeil.HasMeromorphicContinuation E L) (hLa : AnalyticAt ℂ L 1)
    (hGa : AnalyticAt ℂ G 1) (hG1 : G 1 ≠ 0) (hΛ : ∀ s, Λ s = G s * L s)
    (hΛa : AnalyticAt ℂ Λ 1) (hsym : ∀ s, Λ (2 - s) = Λ s) (hL1 : L 1 = 0)
    (h2 : iteratedDeriv 2 Λ 1 ≠ 0) (hr : Module.finrank ℤ E.Point = 2) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  have hΛ1 : Λ 1 = 0 := by rw [hΛ, hL1, mul_zero]
  have hoΛ := order_two_of_symm hΛa hsym hΛ1 h2
  have hfun : Λ = fun s => G s * L s := funext hΛ
  have hmul : analyticOrderAt Λ 1 = analyticOrderAt G 1 + analyticOrderAt L 1 := by
    rw [hfun]; exact analyticOrderAt_mul hGa hLa
  have hG0 : analyticOrderAt G 1 = 0 := hGa.analyticOrderAt_eq_zero.mpr hG1
  rw [hG0, zero_add, hoΛ] at hmul
  refine ⟨L, hc, ?_⟩
  rw [hLa.meromorphicOrderAt_eq, ← hmul, hr]
  rfl

end R2A

#print axioms R2A.deriv_eq_zero_of_symm
#print axioms R2A.order_two_of_symm
#print axioms R2A.weakBSD_rank_two_template
