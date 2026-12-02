import Mathlib
/-! /solve run 6 step 9 (/jspace): the constant, term by term. A shifted-lattice Mellin term equals
(1/4)·(π/16)^(-s) times the integer-lattice term - the 1/4 and (π/16) the numeric check found. -/

theorem shifted_term_scale (x y : ℝ) (hx : 0 < x ^ 2 + y ^ 2) (s : ℂ) :
    ((x / 4 : ℝ) : ℂ) / ((Real.pi * ((y / 4) ^ 2 + (x / 4) ^ 2) : ℝ) : ℂ) ^ s =
      (1 / 4 : ℂ) * ((Real.pi / 16 : ℝ) : ℂ) ^ (-s) * ((x : ℂ) / ((x ^ 2 + y ^ 2 : ℝ) : ℂ) ^ s) := by
  have hpi : 0 < Real.pi / 16 := by positivity
  have hrw : Real.pi * ((y / 4) ^ 2 + (x / 4) ^ 2) = (Real.pi / 16) * (x ^ 2 + y ^ 2) := by ring
  rw [hrw, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hpi.le hx.le, Complex.cpow_neg]
  have h1 : ((Real.pi / 16 : ℝ) : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; intro h; exact absurd h.1 (Complex.ofReal_ne_zero.2 hpi.ne')
  have h2 : ((x ^ 2 + y ^ 2 : ℝ) : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; intro h; exact absurd h.1 (by exact_mod_cast hx.ne')
  field_simp
  push_cast
  ring
