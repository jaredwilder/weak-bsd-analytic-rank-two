import Mathlib
/-! COWBOY R1 (GAP B2.3, δ_image core): on y² = x³ − n²x with x = m/e in lowest terms, the cleared
equation Y² = e·m·(m−ne)·(m+ne) forces e to be a perfect square (every congruent curve). -/

theorem den_is_square (m e n Y : ℤ) (he : 0 < e) (hco : IsCoprime e m)
    (h : Y ^ 2 = e * (m * (m - n * e) * (m + n * e))) : ∃ a : ℤ, e = a ^ 2 := by
  have c1 : IsCoprime e (m - n * e) := by
    rw [show m - n * e = m + e * (-n) by ring]; exact hco.add_mul_left_right (-n)
  have c2 : IsCoprime e (m + n * e) := by
    rw [show m + n * e = m + e * n by ring]; exact hco.add_mul_left_right n
  have hc : IsCoprime e (m * (m - n * e) * (m + n * e)) := (hco.mul_right c1).mul_right c2
  obtain ⟨a, ha | ha⟩ := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp hc) h.symm
  · exact ⟨a, ha⟩
  · exfalso
    have : -a ^ 2 ≤ 0 := by nlinarith [sq_nonneg a]
    omega

/-! COWBOY R3 (GAP B2.3, δ_image second coordinate): the generic square-class engine, and its use for
x − n: if (m−ne)·(m(m+ne)) = W², m, e coprime, then m − ne = ± g·s² with g ∣ 2n². -/

theorem square_class_of_mul (u V W K : ℤ) (hu : u ≠ 0) (h : W ^ 2 = u * V)
    (hdiv : ∀ g : ℤ, g ∣ u → g ∣ V → g ∣ K) :
    ∃ g s : ℤ, g ∣ K ∧ (u = g * s ^ 2 ∨ u = -(g * s ^ 2)) := by
  have hpos : 0 < Int.gcd u V := Int.gcd_pos_of_ne_zero_left V hu
  obtain ⟨g, m1, R1, hg, hgcd, hm1, hR1⟩ := Int.exists_gcd_one' hpos
  have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have hgu : (g : ℤ) ∣ u := ⟨m1, by rw [hm1]; ring⟩
  have hgV : (g : ℤ) ∣ V := ⟨R1, by rw [hR1]; ring⟩
  have hgK := hdiv g hgu hgV
  have hW : W ^ 2 = (g : ℤ) ^ 2 * (m1 * R1) := by rw [h, hm1, hR1]; ring
  have hgW : (g : ℤ) ∣ W := (Int.pow_dvd_pow_iff two_ne_zero).1 ⟨m1 * R1, hW⟩
  obtain ⟨w, hw⟩ := hgW
  have hmR : m1 * R1 = w ^ 2 := by
    have : (g : ℤ) ^ 2 * (m1 * R1) = (g : ℤ) ^ 2 * w ^ 2 := by rw [← hW, hw]; ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hg0) this
  obtain ⟨s, hs | hs⟩ := Int.sq_of_gcd_eq_one hgcd hmR
  · exact ⟨g, s, hgK, Or.inl (by rw [hm1, hs]; ring)⟩
  · exact ⟨g, s, hgK, Or.inr (by rw [hm1, hs]; ring)⟩

theorem second_class (m n e W : ℤ) (hu : m - n * e ≠ 0) (hco : IsCoprime m e)
    (h : W ^ 2 = (m - n * e) * (m * (m + n * e))) :
    ∃ g s : ℤ, g ∣ 2 * n ^ 2 ∧ (m - n * e = g * s ^ 2 ∨ m - n * e = -(g * s ^ 2)) := by
  refine square_class_of_mul _ _ W _ hu h ?_
  intro g h1 h2
  have hce : IsCoprime (m - n * e) e := by
    rw [show m - n * e = m + (-n) * e by ring]
    exact (IsCoprime.add_mul_right_left_iff).2 hco
  have hge : IsCoprime g e := by
    obtain ⟨k, hk⟩ := h1; rw [hk] at hce; exact hce.of_mul_left_left
  have hd : g ∣ 2 * n ^ 2 * e ^ 2 := by
    have : 2 * n ^ 2 * e ^ 2 = m * (m + n * e) - (m - n * e) * (m + 2 * n * e) := by ring
    rw [this]; exact dvd_sub h2 (dvd_mul_of_dvd_left h1 _)
  exact (hge.pow_right (n := 2)).dvd_of_dvd_mul_right hd


/-! GENERAL (every congruent curve y² = x³ − n²x, n ≠ 0): every affine point with y ≠ 0 has x = g·r², g ∣ n². -/
theorem congruent_first_coord (n : ℤ) (x y : ℚ) (h : y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x) (hy : y ≠ 0) :
    ∃ g : ℤ, g ∣ n ^ 2 ∧ ∃ r : ℚ, r ≠ 0 ∧ x = g * r ^ 2 := by
  have hx0 : x ≠ 0 := by
    rintro rfl; apply hy; have : y ^ 2 = 0 := by rw [h]; ring
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  set m := x.num with hm
  set e : ℤ := (x.den : ℤ) with he
  have he0 : 0 < e := by rw [he]; exact_mod_cast x.den_pos
  have hco : IsCoprime e m := by rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]; exact x.reduced
  have hm0 : m ≠ 0 := Rat.num_ne_zero.2 hx0
  have hxe : x = (m : ℚ) / e := (Rat.num_div_den x).symm
  have he0' : (e : ℚ) ≠ 0 := by exact_mod_cast he0.ne'
  have key : y ^ 2 * (e : ℚ) ^ 3 = (m : ℚ) ^ 3 - (n : ℚ) ^ 2 * m * (e : ℚ) ^ 2 := by
    have : ∀ M E : ℚ, E ≠ 0 → x = M / E → y ^ 2 * E ^ 3 = M ^ 3 - (n : ℚ) ^ 2 * M * E ^ 2 := by
      intro M E hE hxx; rw [h, hxx]; field_simp
    exact this _ _ he0' hxe
  have hs : IsSquare (((e * (m * ((m - n * e) * (m + n * e)))) : ℤ) : ℚ) := by
    refine ⟨y * (e : ℚ) ^ 2, ?_⟩
    push_cast; linear_combination (-(e : ℚ)) * key
  obtain ⟨Z, hZ⟩ := Rat.isSquare_intCast_iff.1 hs
  obtain ⟨a, ha⟩ := den_is_square m e n Z he0 hco (by linear_combination -hZ)
  have ha0 : a ≠ 0 := by rintro rfl; rw [ha] at he0; norm_num at he0
  obtain ⟨g, s, hg, hms⟩ := square_class_of_mul m (e * ((m - n * e) * (m + n * e))) Z (n ^ 2) hm0
    (by linear_combination -hZ) (by
      intro g h1 h2
      have hge : IsCoprime g e := by
        obtain ⟨k, hk⟩ := h1; have := hco.symm; rw [hk] at this; exact this.of_mul_left_left
      have h3 : g ∣ (m - n * e) * (m + n * e) := hge.dvd_of_dvd_mul_left h2
      have h4 : g ∣ n ^ 2 * e ^ 2 := by
        have : n ^ 2 * e ^ 2 = m * m - (m - n * e) * (m + n * e) := by ring
        rw [this]; exact dvd_sub (dvd_mul_of_dvd_left h1 m) h3
      exact (hge.pow_right (n := 2)).dvd_of_dvd_mul_right h4)
  have hs0 : s ≠ 0 := by rintro rfl; apply hm0; rcases hms with h' | h' <;> rw [h'] <;> ring
  have hea : (e : ℚ) = (a : ℚ) ^ 2 := by exact_mod_cast ha
  rcases hms with h' | h'
  · refine ⟨g, hg, (s : ℚ) / a, div_ne_zero (by exact_mod_cast hs0) (by exact_mod_cast ha0), ?_⟩
    rw [hxe, hea, h']; push_cast; field_simp
  · refine ⟨-g, (neg_dvd).2 hg, (s : ℚ) / a, div_ne_zero (by exact_mod_cast hs0) (by exact_mod_cast ha0), ?_⟩
    rw [hxe, hea, h']; push_cast; field_simp

#print axioms congruent_first_coord
