import Mathlib

/-! /solve#2 step 13: the p = 3 wall of E5_red_count, GENERAL lemma. For any valuation and any integral a,
v(r³ + a·r) ≤ 1 forces v(r) ≤ 1. This replaces the E32-only (a = -1) cube lemma in the minimal-model chain,
so the count bridge holds at every odd prime for every y² = x³ + a x with a integral. -/

theorem val_le_one_of_cube_add {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) {a r : K} (ha : v a ≤ 1) (h : v (r ^ 3 + a * r) ≤ 1) : v r ≤ 1 := by
  by_contra hr
  push_neg at hr
  have hlt : v (a * r) < v (r ^ 3) := by
    rw [map_mul, map_pow]
    calc v a * v r ≤ v r := mul_le_of_le_one_left' ha
      _ = v r ^ 1 := (pow_one _).symm
      _ < v r ^ 3 := pow_lt_pow_right₀ hr (by norm_num)
  rw [add_comm, Valuation.map_add_eq_of_lt_right v hlt, map_pow] at h
  have : (1 : Γ₀) < v r ^ 3 := one_lt_pow₀ hr (by norm_num)
  exact absurd h (not_le.mpr this)
