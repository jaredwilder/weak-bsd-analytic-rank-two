import Mathlib
/-! JSPACE s15 (GAP 1 for eta-product curves): Mathlib HAS the eta S-law (eta_comp_eq_csqrt_I_inv). The T-side:
η(m(z+1)) = e^{2πi m/24} η(mz), and ANY eta-product ∏ η(mz)^{e m} with 24 ∣ Σ m·e(m) is 1-periodic.
32a's form η(4z)²η(8z)² has Σ = 4·2 + 8·2 = 24: periodic, the first modularity condition. -/

open Complex
open scoped Real

theorem eta_shift (m : ℕ) (z : ℂ) :
    ModularForm.eta (m * (z + 1)) = cexp (2 * π * I * m / 24) * ModularForm.eta (m * z) := by
  have hq1 : Function.Periodic.qParam 1 (m * (z + 1)) = Function.Periodic.qParam 1 (m * z) := by
    simp only [Function.Periodic.qParam]
    rw [show 2 * π * I * (↑m * (z + 1)) / ((1 : ℝ) : ℂ) = 2 * π * I * (↑m * z) / ((1 : ℝ) : ℂ) + m * (2 * π * I) by
      push_cast; ring, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  have hq24 : Function.Periodic.qParam 24 (m * (z + 1)) =
      cexp (2 * π * I * m / 24) * Function.Periodic.qParam 24 (m * z) := by
    simp only [Function.Periodic.qParam]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [ModularForm.eta, ModularForm.eta_q, hq1, hq24]
  ring

/-- GENERAL eta-product periodicity: any exponent function e with 24 ∣ Σ m·e(m). -/
theorem etaProd_periodic (S : Finset ℕ) (e : ℕ → ℕ) (h24 : 24 ∣ ∑ m ∈ S, m * e m) (z : ℂ) :
    ∏ m ∈ S, ModularForm.eta (m * (z + 1)) ^ e m = ∏ m ∈ S, ModularForm.eta (m * z) ^ e m := by
  simp_rw [eta_shift, mul_pow, Finset.prod_mul_distrib]
  have hone : ∏ m ∈ S, cexp (2 * π * I * m / 24) ^ e m = 1 := by
    have hsum : ∏ m ∈ S, cexp (2 * π * I * m / 24) ^ e m =
        cexp (2 * π * I * ((∑ m ∈ S, m * e m : ℕ) : ℂ) / 24) := by
      simp_rw [← Complex.exp_nat_mul]
      rw [← Complex.exp_sum]
      congr 1
      push_cast
      rw [Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl (fun m _ => by ring)
    rw [hsum]
    obtain ⟨c, hc⟩ := h24
    rw [hc]
    push_cast
    rw [show 2 * π * I * (24 * (c : ℂ)) / 24 = c * (2 * π * I) by ring]
    exact Complex.exp_nat_mul_two_pi_mul_I c
  rw [hone, one_mul]

/-- 32a's form η(4z)²η(8z)² is 1-periodic. -/
example (z : ℂ) :
    ∏ m ∈ ({4, 8} : Finset ℕ), ModularForm.eta (m * (z + 1)) ^ (2 : ℕ) =
    ∏ m ∈ ({4, 8} : Finset ℕ), ModularForm.eta (m * z) ^ (2 : ℕ) :=
  etaProd_periodic {4, 8} (fun _ => 2) (by decide) z

#print axioms etaProd_periodic
