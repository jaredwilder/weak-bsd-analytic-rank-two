import Mathlib

open Complex ModularForm
open scoped Real

namespace JTP

lemma tri_cast (m : ℕ) : (((m * (m + 1) / 2 : ℕ)) : ℂ) * 2 = m * (m + 1) := by
  have h : 2 ∣ m * (m + 1) := (Nat.even_mul_succ_self m).two_dvd
  have : (m * (m + 1) / 2) * 2 = m * (m + 1) := Nat.div_mul_cancel h
  exact_mod_cast this

lemma qnorm (w : ℂ) (hw : 0 < w.im) : ‖cexp (2 * π * I * w)‖ < 1 := by
  rw [Complex.norm_exp]
  have : (2 * π * I * w).re = -(2 * π * w.im) := by simp [Complex.mul_re]
  rw [this, ← Real.exp_zero, Real.exp_lt_exp]; have := Real.pi_pos; nlinarith

lemma term (w : ℂ) (m : ℕ) :
    cexp (2 * π * I * w * (((2 * m + 1 : ℕ) : ℂ) ^ 2 / 8)) =
      cexp (2 * π * I * w / 8) * cexp (2 * π * I * w) ^ (m * (m + 1) / 2) := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  have h := tri_cast m
  have : (((m * (m + 1) / 2 : ℕ)) : ℂ) = m * (m + 1) / 2 := by
    rw [eq_div_iff two_ne_zero]; exact h
  rw [this]; push_cast; ring

lemma pre (w : ℂ) : Function.Periodic.qParam 24 w ^ 3 = cexp (2 * π * I * w / 8) := by
  rw [Function.Periodic.qParam, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

theorem hJ_of
    (J1 : ∀ q : ℂ, ‖q‖ < 1 → (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 3 =
      ∑' m : ℕ, ((-1 : ℂ) ^ m * (2 * m + 1)) * q ^ (m * (m + 1) / 2)) :
    ∀ w : ℂ, 0 < w.im → η w ^ 3 =
      ∑' m : ℕ, ((-1 : ℂ) ^ m * (2 * m + 1)) *
        cexp (2 * π * I * w * (((2 * m + 1 : ℕ) : ℂ) ^ 2 / 8)) := by
  intro w hw
  rw [show (∑' m : ℕ, ((-1 : ℂ) ^ m * (2 * m + 1)) *
        cexp (2 * π * I * w * (((2 * m + 1 : ℕ) : ℂ) ^ 2 / 8))) = cexp (2 * π * I * w / 8) *
      ∑' m : ℕ, ((-1 : ℂ) ^ m * (2 * m + 1)) * cexp (2 * π * I * w) ^ (m * (m + 1) / 2) by
    rw [← tsum_mul_left]; congr 1; funext m; rw [term]; ring]
  rw [← J1 _ (qnorm w hw), ModularForm.eta, mul_pow, pre]
  simp_rw [eta_q_eq_pow]

theorem hG_of
    (G1 : ∀ q : ℂ, ‖q‖ < 1 → (∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1))) ^ 2 / ∏' n : ℕ, (1 - q ^ (n + 1)) =
      ∑' k : ℕ, q ^ (k * (k + 1) / 2)) :
    ∀ w : ℂ, 0 < w.im → η (2 * w) ^ 2 / η w =
      ∑' k : ℕ, cexp (2 * π * I * w * (((2 * k + 1 : ℕ) : ℂ) ^ 2 / 8)) := by
  intro w hw
  simp_rw [term]
  rw [tsum_mul_left, ← G1 _ (qnorm w hw), ModularForm.eta, ModularForm.eta]
  simp_rw [eta_q_eq_pow]
  have e2 : cexp (2 * π * I * (2 * w)) = cexp (2 * π * I * w) ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have e3 : Function.Periodic.qParam 24 (2 * w) ^ 2 = cexp (2 * π * I * w / 8) * Function.Periodic.qParam 24 w := by
    simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hq : Function.Periodic.qParam 24 w ≠ 0 := Complex.exp_ne_zero _
  rw [e2, mul_pow, e3]
  field_simp

end JTP
