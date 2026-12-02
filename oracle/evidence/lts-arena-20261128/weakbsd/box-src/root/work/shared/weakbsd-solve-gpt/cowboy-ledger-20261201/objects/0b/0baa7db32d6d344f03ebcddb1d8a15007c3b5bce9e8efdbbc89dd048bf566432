import FormalConjectures.Millennium.BSD
import Mathlib
/-! Safe reciprocal-Gamma completion preserves central order. -/
namespace GPT62GammaUnit
open Complex
noncomputable def U (N : ℂ) (s : ℂ) : ℂ :=
  (exp (log N * (s / 2)) * (Gammaℂ s / 2))⁻¹

theorem U_differentiable (N : ℂ) : Differentiable ℂ (U N) := by
  have he : U N = fun s : ℂ =>
      exp (-(log N * (s / 2))) * (2 * (Gammaℂ s)⁻¹) := by
    funext s
    simp [U, div_eq_mul_inv, exp_neg, mul_assoc, mul_comm, mul_left_comm]
  rw [he]
  have hg := differentiable_Gammaℂ_inv
  fun_prop

theorem U_nonzero_one (N : ℂ) : U N 1 ≠ 0 := by
  unfold U
  apply inv_ne_zero
  apply mul_ne_zero (exp_ne_zero _)
  have hg : Gammaℂ (1 : ℂ) ≠ 0 := by
    rw [Gammaℂ_one]
    exact div_ne_zero one_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  exact div_ne_zero hg (by norm_num)

theorem order_uncompletion (N : ℂ) (Λ : ℂ → ℂ)
    (hΛ : AnalyticAt ℂ Λ 1) :
    analyticOrderAt (fun s => U N s * Λ s) 1 =
      analyticOrderAt Λ 1 := by
  have hU : AnalyticAt ℂ (U N) 1 := (U_differentiable N).analyticAt 1
  have hzero : analyticOrderAt (U N) 1 = 0 :=
    hU.analyticOrderAt_eq_zero.mpr (U_nonzero_one N)
  change analyticOrderAt (U N * Λ) 1 = _
  rw [analyticOrderAt_mul hU hΛ, hzero, zero_add]

theorem whole_from_completed_rank
    (H : ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
      ∃ (N : ℂ) (Λ : ℂ → ℂ),
        (∀ s : ℂ, AnalyticAt ℂ Λ s) ∧
        (∀ s : ℂ, 3 / 2 < s.re →
          U N s * Λ s = E.LSeries s) ∧
        analyticOrderAt Λ 1 = Module.finrank ℤ E.Point) :
    type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  obtain ⟨N, Λ, hΛ, he, horder⟩ := H E
  let L : ℂ → ℂ := fun s => U N s * Λ s
  have hL : HasseWeil.HasAnalyticContinuation E L := by
    constructor
    · intro s
      exact ((U_differentiable N).analyticAt s).mul (hΛ s)
    · exact he
  refine ⟨L, hL.hasMeromorphicContinuation, ?_⟩
  rw [(hL.1 1).meromorphicOrderAt_eq, order_uncompletion N Λ (hΛ 1), horder]
  rfl

#print axioms U_differentiable
#print axioms U_nonzero_one
#print axioms order_uncompletion
#print axioms whole_from_completed_rank
end GPT62GammaUnit
