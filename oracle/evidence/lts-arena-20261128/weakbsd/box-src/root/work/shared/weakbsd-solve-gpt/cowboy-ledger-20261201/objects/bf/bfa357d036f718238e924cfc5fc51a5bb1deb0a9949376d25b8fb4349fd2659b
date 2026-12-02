import FormalConjectures.Millennium.BSD
/-! /solve#4 step 17 (/jspace): the p = 3 HOLE in the official-side chain (join5 needs v(3) = 1). For y² = x³ - x
the a₆ change-of-variables formula gives r³ - r integral; this forces r integral with NO assumption on v(3). -/

theorem val_le_one_of_cube_sub {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) {x : K} (h : v (x ^ 3 - x) ≤ 1) : v x ≤ 1 := by
  by_contra hx
  push_neg at hx
  have h13 : v x ^ 1 < v x ^ 3 := pow_lt_pow_right₀ hx (by norm_num)
  rw [pow_one] at h13
  have hlt : v (-x) < v (x ^ 3) := by rwa [Valuation.map_neg, map_pow]
  have heq : v (x ^ 3 + -x) = v (x ^ 3) := Valuation.map_add_eq_of_lt_left v hlt
  rw [← sub_eq_add_neg, map_pow] at heq
  rw [heq] at h
  exact absurd (lt_of_lt_of_le (lt_trans hx h13) h) (lt_irrefl 1)

#print axioms val_le_one_of_cube_sub
