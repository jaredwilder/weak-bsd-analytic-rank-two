theorem v2_five : padicValRat 2 (5 : ℚ) = 0 := by
  rw [show (5 : ℚ) = ((5 : ℕ) : ℚ) by norm_num, padicValRat.of_nat]
  simp [padicValNat.eq_zero_of_not_dvd (show ¬ 2 ∣ 5 by norm_num)]

theorem slope_E (x y : ℚ) (hny : y ≠ E.negY x y) :
    E.slope x x y y = (3 * x ^ 2 - 5 ^ 2) / (2 * y) := by
  rw [Affine.slope_of_Y_ne rfl hny]
  simp only [E, Affine.negY]
  congr 1 <;> ring

theorem addX_E (x y : ℚ) (hny : y ≠ E.negY x y) :
    E.addX x x (E.slope x x y y) = ((3 * x ^ 2 - 5 ^ 2) / (2 * y)) ^ 2 - 2 * x := by
  rw [Affine.addX, slope_E x y hny]
  simp only [E]
  ring

/-- the 2-adic doubling step inside Mathlib's group law. -/
theorem dbl_step (x y : ℚ) (h : E.Nonsingular x y) (hv : padicValRat 2 x < 0) :
    ∃ (x' y' : ℚ) (h' : E.Nonsingular x' y'),
      Point.some x y h + Point.some x y h = Point.some x' y' h' ∧ padicValRat 2 x' = padicValRat 2 x - 2 := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hv
  have he := eqn h
  have hy : y ≠ 0 := by
    rintro rfl
    have h3 : padicValRat 2 (x ^ 3) = padicValRat 2 (5 ^ 2 * x) := by
      have : x ^ 3 = 5 ^ 2 * x := by linear_combination -he
      rw [this]
    rw [padicValRat.pow, padicValRat.mul (by norm_num) hx0, padicValRat.pow, v2_five] at h3
    push_cast at h3; linarith
  have hny : y ≠ E.negY x y := by
    simp only [E, Affine.negY]; intro h'; apply hy; linarith
  have hd := Point.add_self_of_Y_ne (h₁ := h) hny
  refine ⟨_, _, _, hd, ?_⟩
  rw [addX_E x y hny]
  exact dbl_v2' 5 x y (by norm_num) v2_five hy he hv

theorem P_ns : E.Nonsingular (-4) 6 := by
  rw [Affine.nonsingular_iff]
  refine ⟨by rw [Affine.equation_iff]; norm_num [E], ?_⟩
  left; norm_num [E]

/-- the base point P = (-4, 6). -/
noncomputable def P : E.Point := Point.some (-4) 6 P_ns

theorem v2_base : padicValRat 2 (1681 / 144 : ℚ) = -4 := by
  have h1681 : padicValRat 2 (1681 : ℚ) = 0 := by
    rw [show (1681 : ℚ) = ((1681 : ℕ) : ℚ) by norm_num, padicValRat.of_nat]
    simp [padicValNat.eq_zero_of_not_dvd (show ¬ 2 ∣ 1681 by norm_num)]
  have h9 : padicValRat 2 (9 : ℚ) = 0 := by
    rw [show (9 : ℚ) = ((9 : ℕ) : ℚ) by norm_num, padicValRat.of_nat]
    simp [padicValNat.eq_zero_of_not_dvd (show ¬ 2 ∣ 9 by norm_num)]
  have h2 : padicValRat 2 (2 : ℚ) = 1 := by simpa using padicValRat.self (p := 2) (by norm_num)
  rw [show (144 : ℚ) = 2 ^ 4 * 9 by norm_num, padicValRat.div (by norm_num) (by norm_num),
    padicValRat.mul (by norm_num) (by norm_num), padicValRat.pow, h1681, h9, h2]
  norm_num

theorem chain (k : ℕ) : ∃ (x y : ℚ) (h : E.Nonsingular x y),
    (2 ^ (k + 1)) • P = Point.some x y h ∧ padicValRat 2 x = -4 - 2 * k := by
  induction k with
  | zero =>
    have hny : (6 : ℚ) ≠ E.negY (-4) 6 := by simp only [E, Affine.negY]; norm_num
    have hd := Point.add_self_of_Y_ne (h₁ := P_ns) hny
    refine ⟨_, _, _, by rw [pow_one, two_nsmul]; exact hd, ?_⟩
    rw [addX_E _ _ hny]
    norm_num
    exact v2_base
  | succ k ih =>
    obtain ⟨x, y, h, hk, hv⟩ := ih
    obtain ⟨x', y', h', hd, hv'⟩ := dbl_step x y h (by rw [hv]; push_cast; linarith)
    refine ⟨x', y', h', ?_, ?_⟩
    · rw [pow_succ, mul_nsmul, two_nsmul, hk, hd]
    · rw [hv', hv]; push_cast; ring

