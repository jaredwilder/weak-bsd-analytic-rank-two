
/-- GAP piece: every rational point of y^2 = x^3 - 15x + 22 has x in {2, 3, -1}
    (2-isogeny onto y^2 = x^3 + 1, then C36D.rat_points). -/
theorem C15_rat_x (x y : ℚ) (h : y ^ 2 = x ^ 3 - 15 * x + 22) : x = 2 ∨ x = 3 ∨ x = -1 := by
  by_cases hX : x - 2 = 0
  · left; linarith
  have hy : y ^ 2 = (x - 2) * ((x - 2) ^ 2 + 6 * (x - 2) - 3) := by rw [h]; ring
  have hX2 : (x - 2) ^ 2 ≠ 0 := pow_ne_zero 2 hX
  have key := C36D.rat_points (y ^ 2 / (4 * (x - 2) ^ 2) - 1) (y * (-3 - (x - 2) ^ 2) / (8 * (x - 2) ^ 2)) (by
    rw [div_pow, mul_pow, hy]
    field_simp
    ring)
  have hc : ∀ c : ℚ, y ^ 2 / (4 * (x - 2) ^ 2) - 1 = c →
      (x - 2) ^ 2 + 6 * (x - 2) - 3 = 4 * (c + 1) * (x - 2) := by
    intro c hc
    have h1 : y ^ 2 = (c + 1) * (4 * (x - 2) ^ 2) :=
      (div_eq_iff (mul_ne_zero four_ne_zero hX2)).mp (by linarith)
    rw [hy] at h1
    apply mul_left_cancel₀ hX
    linear_combination h1
  rcases key with ⟨hu, -⟩ | ⟨hu, -⟩ | ⟨hu, -⟩
  · have := hc _ hu
    exfalso
    exact C36D.rat_sq_ne_three ((x - 2 + 3) / 2) (by linear_combination this / 4)
  · have := hc _ hu
    have hq : (x - 3) * (x + 1) = 0 := by linear_combination this
    rcases mul_eq_zero.1 hq with h1 | h1
    · right; left; linarith
    · right; right; linarith
  · have := hc _ hu
    exfalso
    exact C36D.rat_sq_ne_three ((x - 2 - 3) / 2) (by linear_combination this / 4)

#print axioms C15_rat_x
