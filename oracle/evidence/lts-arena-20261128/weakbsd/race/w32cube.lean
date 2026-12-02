
/-- shift bound for a₄ = 4: v(x³ + 4x) ≤ 1 with v 4 ≤ 1 forces v x ≤ 1. -/
theorem val_le_one_of_cube_add4 {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) (h4 : v (4 : K) ≤ 1) {x : K} (h : v (x ^ 3 + 4 * x) ≤ 1) : v x ≤ 1 := by
  by_contra hx
  push_neg at hx
  have h13 : v x ^ 1 < v x ^ 3 := pow_lt_pow_right₀ hx (by norm_num)
  rw [pow_one] at h13
  have hlt : v (4 * x) < v (x ^ 3) := by
    rw [map_mul, map_pow]
    calc v 4 * v x ≤ 1 * v x := mul_le_mul' h4 le_rfl
      _ = v x := one_mul _
      _ < v x ^ 3 := h13
  have heq : v (x ^ 3 + 4 * x) = v (x ^ 3) := Valuation.map_add_eq_of_lt_left v hlt
  rw [heq, map_pow] at h
  exact absurd (lt_of_lt_of_le (lt_trans hx h13) h) (lt_irrefl 1)
