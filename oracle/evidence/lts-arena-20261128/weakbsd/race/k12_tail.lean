
/-! KBK process r12: RANK-0 point classification for 32a4 (y² = x³ - 11x + 14) and 32a3 (y² = x³ - 11x - 14),
through the 2-isogeny y(y² ± 6y + 1) -> X(X² ∓ 12X + 32) ≅ 32a and 32a's CLEAN classification. -/

theorem isog_core (e y Y : ℚ) (he : e = 1 ∨ e = -1) (hy : y ≠ 0)
    (h : Y ^ 2 = y * (y ^ 2 + 6 * e * y + 1)) : Y * (1 - y ^ 2) = 0 := by
  have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy
  have hX : Y ^ 2 / y ^ 2 = (y ^ 2 + 6 * e * y + 1) / y := by rw [h]; field_simp
  have key : (Y * (1 - y ^ 2) / y ^ 2 / 8) ^ 2 =
      ((Y ^ 2 / y ^ 2 - 4 * e) / 4) ^ 3 - (Y ^ 2 / y ^ 2 - 4 * e) / 4 := by
    rw [hX]
    simp only [div_pow, mul_pow]
    rw [h]
    field_simp
    rcases he with rfl | rfl <;> ring
  have hs := E32_rat_point_y_eq_zero _ _ key
  rcases div_eq_zero_iff.1 hs with h1 | h1
  · rcases div_eq_zero_iff.1 h1 with h2 | h2
    · exact h2
    · exact absurd h2 hy2
  · norm_num at h1

theorem rat_points_32a34 (e y Y : ℚ) (he : e = 1 ∨ e = -1)
    (h : Y ^ 2 = y * (y ^ 2 + 6 * e * y + 1)) :
    (y = 0 ∧ Y = 0) ∨ (e = 1 ∧ y = -1 ∧ (Y = 2 ∨ Y = -2)) := by
  by_cases hy : y = 0
  · left; refine ⟨hy, ?_⟩
    subst hy
    have : Y ^ 2 = 0 := by linear_combination h
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  · right
    rcases mul_eq_zero.1 (isog_core e y Y he hy h) with hY | hy1
    · exfalso
      subst hY
      have hq : y ^ 2 + 6 * e * y + 1 = 0 := by
        have : y * (y ^ 2 + 6 * e * y + 1) = 0 := by linear_combination -h
        exact (mul_eq_zero.1 this).resolve_left hy
      apply rat_sq_ne_two ((y + 3 * e) / 2)
      rcases he with rfl | rfl <;> linear_combination hq / 4
    · have hy' : (y - 1) * (y + 1) = 0 := by linear_combination -hy1
      rcases mul_eq_zero.1 hy' with h1 | h1
      · exfalso
        have hy1' : y = 1 := by linear_combination h1
        subst hy1'
        rcases he with rfl | rfl
        · exact rat_sq_ne_two (Y / 2) (by linear_combination h / 4)
        · nlinarith [sq_nonneg Y]
      · have hym : y = -1 := by linear_combination h1
        subst hym
        rcases he with rfl | rfl
        · refine ⟨rfl, rfl, ?_⟩
          have : (Y - 2) * (Y + 2) = 0 := by linear_combination h
          rcases mul_eq_zero.1 this with h2 | h2
          · left; linear_combination h2
          · right; linear_combination h2
        · exfalso; nlinarith [sq_nonneg Y]

/-- 32a4: the only affine rational points of y² = x³ - 11x + 14 are (2,0), (1,±2). -/
theorem rat_points_32a4 (x y : ℚ) (h : y ^ 2 = x ^ 3 - 11 * x + 14) :
    (x = 2 ∧ y = 0) ∨ (x = 1 ∧ (y = 2 ∨ y = -2)) := by
  rcases rat_points_32a34 1 (x - 2) y (Or.inl rfl) (by linear_combination h) with ⟨h1, h2⟩ | ⟨_, h1, h2⟩
  · left; exact ⟨by linear_combination h1, h2⟩
  · right; exact ⟨by linear_combination h1, h2⟩

/-- 32a3: the only affine rational point of y² = x³ - 11x - 14 is (-2,0). -/
theorem rat_points_32a3 (x y : ℚ) (h : y ^ 2 = x ^ 3 - 11 * x - 14) : x = -2 ∧ y = 0 := by
  rcases rat_points_32a34 (-1) (x + 2) y (Or.inr rfl) (by linear_combination h) with ⟨h1, h2⟩ | ⟨h1, _, _⟩
  · exact ⟨by linear_combination h1, h2⟩
  · norm_num at h1

#print axioms rat_points_32a4
#print axioms rat_points_32a3
