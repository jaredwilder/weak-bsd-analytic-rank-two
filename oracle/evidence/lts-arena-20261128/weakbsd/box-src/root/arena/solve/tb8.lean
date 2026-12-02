import FormalConjectures.Millennium.BSD

/-! /solve step 8 (/thinkbigger) shot: bridge rung 2 - the first coefficient of the inverse local
power series is a_p. General algebra fact: for f = 1 - a X + q X^2, coeff 1 (f⁻¹) = a. -/

open PowerSeries

theorem coeff_one_inv_quad (a q : ℤ) :
    coeff 1 (invOfUnit ((1 : PowerSeries ℤ) - C a * X + C q * X ^ 2) 1) = a := by
  set f : PowerSeries ℤ := (1 : PowerSeries ℤ) - C a * X + C q * X ^ 2 with hf
  have hc : constantCoeff f = ((1 : ℤˣ) : ℤ) := by simp [hf]
  have h := PowerSeries.mul_invOfUnit f 1 hc
  set g := invOfUnit f 1
  have h0 := congrArg (coeff 0) h
  have h1 := congrArg (coeff 1) h
  simp only [coeff_mul, Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_cons, Finset.sum_singleton, Finset.sum_map] at h0 h1
  simp [hf, coeff_one, coeff_C_mul_X_pow] at h0 h1
  rw [h0, coeff_mul_X_pow'] at h1
  simp at h1
  linarith
