import Mathlib

/-! /solve run 4 step 14 (/thinkbigger): the VALUATION bridge of "E32 not good at 2", in Mathlib's own
value group ℤᵐ⁰. Δ' = u⁻¹²Δ with v(Δ) = exp(-6); a unit Δ' would need v(u)¹² = exp(-6): impossible. -/

open WithZero

theorem pow12_ne_exp_neg6 (x : ℤᵐ⁰) : x ^ 12 ≠ exp (-6 : ℤ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using (WithZero.exp_ne_zero (a := (-6 : ℤ))).symm
  · rw [← WithZero.exp_log hx, ← WithZero.exp_nsmul]
    intro h
    have := WithZero.exp_injective h
    simp at this
    omega

theorem pow4_eq_imp_pow12 (x : ℤᵐ⁰) (h : x ^ 4 = exp (-4 : ℤ)) : x ^ 12 = exp (-12 : ℤ) := by
  rw [show (12 : ℕ) = 4 * 3 from rfl, pow_mul, h, ← WithZero.exp_nsmul]; norm_num
