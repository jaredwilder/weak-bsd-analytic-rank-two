import FormalConjectures.Millennium.BSD
import Mathlib
/-! Corrected completion factor at the centre, and symmetry-only countermodels. -/
namespace FearlessBSD
open Complex

noncomputable def U (N : ℂ) (s : ℂ) :=
  exp (-(log N * (s / 2))) * (2 * (Gammaℂ s)⁻¹)

theorem gamma_unit_order (F : ℂ → ℂ) (N : ℂ)
    (hf : AnalyticAt ℂ F 1) :
    analyticOrderAt (U N * F) 1 = analyticOrderAt F 1 := by
  have he : Differentiable ℂ (fun s : ℂ => exp (-(log N * (s / 2)))) := by fun_prop
  have hc : Differentiable ℂ (fun _ : ℂ => (2 : ℂ)) := differentiable_const _
  have hu : AnalyticAt ℂ (U N) 1 :=
    (he.mul (hc.mul differentiable_Gammaℂ_inv)).analyticAt 1
  have hne : U N 1 ≠ 0 := by
    unfold U
    exact mul_ne_zero (exp_ne_zero _) (mul_ne_zero (by norm_num)
      (inv_ne_zero (by rw [Gammaℂ_one]; exact div_ne_zero one_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero))))
  rw [analyticOrderAt_mul hu hf, hu.analyticOrderAt_eq_zero.mpr hne, zero_add]

theorem symmetry_all_orders (n : ℕ) :
    ∃ F : ℂ → ℂ, (∀ s, AnalyticAt ℂ F s) ∧
      (∀ s, F (2 - s) = (-1 : ℂ)^n * F s) ∧
      analyticOrderAt F 1 = n := by
  refine ⟨fun s => (s-1)^n, fun s => by fun_prop, ?_, ?_⟩
  · intro s
    change (2-s-1)^n = (-1 : ℂ)^n * (s-1)^n
    rw [show 2-s-1 = (-1 : ℂ)*(s-1) by ring, mul_pow]
  · exact analyticOrderAt_centeredMonomial

#print axioms gamma_unit_order
#print axioms symmetry_all_orders
end FearlessBSD
