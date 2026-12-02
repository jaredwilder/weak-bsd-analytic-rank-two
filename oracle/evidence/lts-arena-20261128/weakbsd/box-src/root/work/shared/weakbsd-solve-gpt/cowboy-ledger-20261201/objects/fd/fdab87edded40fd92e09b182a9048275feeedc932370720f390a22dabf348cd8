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

/-! COWBOY R4 (GAP B2.3, the cut that makes |image| ≤ 15): the conic u² − 2v² = 5 has NO rational
point (5-adic descent: 2 is not a square mod 5). Kills the class (1, 2) of the 2-descent of E5. -/

theorem mod5_key : ∀ a b : ZMod 5, a ^ 2 = 2 * b ^ 2 → a = 0 ∧ b = 0 := by decide

theorem no_int_sol : ∀ (k : ℕ) (U V W : ℤ), W.natAbs = k → U ^ 2 - 2 * V ^ 2 = 5 * W ^ 2 → W = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro U V W hk h
    by_contra hW
    have hz : ((U : ZMod 5)) ^ 2 = 2 * ((V : ZMod 5)) ^ 2 := by
      have := congrArg (fun z : ℤ => (z : ZMod 5)) h
      push_cast at this
      have h5 : ((5 : ℤ) : ZMod 5) = 0 := by decide
      simp only [Int.cast_ofNat] at h5
      rw [show ((5 : ZMod 5)) = 0 from rfl, zero_mul, sub_eq_zero] at this
      exact this
    obtain ⟨hU, hV⟩ := mod5_key _ _ hz
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hU hV
    obtain ⟨U1, rfl⟩ := hU
    obtain ⟨V1, rfl⟩ := hV
    have h2 : W ^ 2 = 5 * (U1 ^ 2 - 2 * V1 ^ 2) := by
      have h' : (5 : ℤ) * W ^ 2 = 5 * (5 * (U1 ^ 2 - 2 * V1 ^ 2)) := by
        push_cast at h; linear_combination -h
      exact mul_left_cancel₀ (by norm_num) h'
    have h5W : (5 : ℤ) ∣ W := by
      have : (5 : ℤ) ∣ W ^ 2 := ⟨_, h2⟩
      exact Int.Prime.dvd_pow' (by norm_num) this
    obtain ⟨W1, rfl⟩ := h5W
    have h3 : U1 ^ 2 - 2 * V1 ^ 2 = 5 * W1 ^ 2 := by
      have h' : (5 : ℤ) * (U1 ^ 2 - 2 * V1 ^ 2) = 5 * (5 * W1 ^ 2) := by linear_combination -h2
      exact mul_left_cancel₀ (by norm_num) h'
    have hlt : W1.natAbs < k := by
      rw [← hk, Int.natAbs_mul]
      have : W1.natAbs ≠ 0 := by
        intro h0; apply hW; rw [Int.natAbs_eq_zero.1 h0]; ring
      simp; omega
    have := ih _ hlt U1 V1 W1 rfl h3
    apply hW; rw [this]; ring

theorem no_rat_conic (u v : ℚ) : u ^ 2 - 2 * v ^ 2 ≠ 5 := by
  intro h
  set d : ℤ := (u.den : ℤ) * v.den with hd
  have hd0 : (d : ℚ) ≠ 0 := by rw [hd]; push_cast; exact mul_ne_zero (by exact_mod_cast u.den_nz) (by exact_mod_cast v.den_nz)
  have hu : u * d = (u.num * v.den : ℤ) := by
    rw [hd]; push_cast; rw [← mul_assoc, Rat.mul_den_eq_num]
  have hv : v * d = (v.num * u.den : ℤ) := by
    rw [hd]; push_cast; rw [mul_comm (u.den : ℚ), ← mul_assoc, Rat.mul_den_eq_num]
  have key : ((u.num * v.den : ℤ) : ℚ) ^ 2 - 2 * ((v.num * u.den : ℤ) : ℚ) ^ 2 = 5 * (d : ℚ) ^ 2 := by
    rw [← hu, ← hv]; linear_combination (d : ℚ) ^ 2 * h
  have keyZ : (u.num * v.den) ^ 2 - 2 * (v.num * u.den) ^ 2 = 5 * d ^ 2 := by exact_mod_cast key
  have := no_int_sol _ _ _ d rfl keyZ
  exact hd0 (by rw [this]; simp)



/- COWBOY R5 (GAP B2.3 on E5 itself): every affine point with y ≠ 0 has x = g·r² with g ∣ 25 and
x − 5 = g'·r'² with g' ∣ 50 (num/den clearing + den_is_square + square_class_of_mul). -/
namespace E5Img

theorem clear (x y : ℚ) (h : y ^ 2 = x ^ 3 - 25 * x) :
    (y * (x.den : ℚ) ^ 2) ^ 2 = (((x.den : ℤ) * (x.num * ((x.num - 5 * x.den) * (x.num + 5 * x.den))) : ℤ) : ℚ) := by
  have he0 : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have hxe : x = (x.num : ℚ) / x.den := (Rat.num_div_den x).symm
  have key : ∀ M E : ℚ, E ≠ 0 → x = M / E → y ^ 2 * E ^ 3 = M ^ 3 - 25 * M * E ^ 2 := by
    intro M E hE hx
    rw [h, hx]; field_simp
  have h2 := key _ _ he0 hxe
  push_cast
  linear_combination (x.den : ℚ) * h2

theorem setup (x y : ℚ) (h : y ^ 2 = x ^ 3 - 25 * x) (hy : y ≠ 0) :
    x.num ≠ 0 ∧ 0 < (x.den : ℤ) ∧ IsCoprime (x.den : ℤ) x.num ∧
    ∃ Z : ℤ, Z ^ 2 = (x.den : ℤ) * (x.num * ((x.num - 5 * x.den) * (x.num + 5 * x.den))) := by
  have hx0 : x ≠ 0 := by
    rintro rfl; apply hy; have : y ^ 2 = 0 := by rw [h]; ring
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  refine ⟨Rat.num_ne_zero.2 hx0, by exact_mod_cast x.den_pos, ?_, ?_⟩
  · rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]; exact x.reduced
  · have hs : IsSquare ((((x.den : ℤ) * (x.num * ((x.num - 5 * x.den) * (x.num + 5 * x.den))) : ℤ)) : ℚ) :=
      ⟨y * (x.den : ℚ) ^ 2, by rw [← clear x y h]; ring⟩
    obtain ⟨Z, hZ⟩ := Rat.isSquare_intCast_iff.1 hs
    exact ⟨Z, by rw [hZ]; ring⟩

theorem first_coord (x y : ℚ) (h : y ^ 2 = x ^ 3 - 25 * x) (hy : y ≠ 0) :
    ∃ g : ℤ, g ∣ 25 ∧ ∃ r : ℚ, r ≠ 0 ∧ x = g * r ^ 2 := by
  obtain ⟨hm0, he0, hco, Z, hZ⟩ := setup x y h hy
  set m := x.num
  set e : ℤ := (x.den : ℤ)
  obtain ⟨a, ha⟩ := den_is_square m e 5 Z he0 hco (by rw [hZ]; ring)
  have ha0 : a ≠ 0 := by rintro rfl; rw [ha] at he0; norm_num at he0
  obtain ⟨g, s, hg, hms⟩ := square_class_of_mul m (e * ((m - 5 * e) * (m + 5 * e))) Z 25 hm0
    (by rw [hZ]; ring) (by
      intro g h1 h2
      have hge : IsCoprime g e := by
        obtain ⟨k, hk⟩ := h1; have := hco.symm; rw [hk] at this; exact this.of_mul_left_left
      have h3 : g ∣ (m - 5 * e) * (m + 5 * e) := hge.dvd_of_dvd_mul_left h2
      have h4 : g ∣ 25 * e ^ 2 := by
        have : 25 * e ^ 2 = m * m - (m - 5 * e) * (m + 5 * e) := by ring
        rw [this]; exact dvd_sub (dvd_mul_of_dvd_left h1 m) h3
      exact (hge.pow_right (n := 2)).dvd_of_dvd_mul_right h4)
  have hs0 : s ≠ 0 := by rintro rfl; apply hm0; rcases hms with h' | h' <;> rw [h'] <;> ring
  have hxe : x = (m : ℚ) / e := (Rat.num_div_den x).symm
  have hea : (e : ℚ) = (a : ℚ) ^ 2 := by exact_mod_cast ha
  rcases hms with h' | h'
  · refine ⟨g, hg, (s : ℚ) / a, div_ne_zero (by exact_mod_cast hs0) (by exact_mod_cast ha0), ?_⟩
    rw [hxe, hea, h']; push_cast; field_simp
  · refine ⟨-g, (neg_dvd).2 hg, (s : ℚ) / a, div_ne_zero (by exact_mod_cast hs0) (by exact_mod_cast ha0), ?_⟩
    rw [hxe, hea, h']; push_cast; field_simp

theorem second_coord (x y : ℚ) (h : y ^ 2 = x ^ 3 - 25 * x) (hy : y ≠ 0) :
    ∃ g : ℤ, g ∣ 50 ∧ ∃ r : ℚ, r ≠ 0 ∧ x - 5 = g * r ^ 2 := by
  obtain ⟨hm0, he0, hco, Z, hZ⟩ := setup x y h hy
  set m := x.num
  set e : ℤ := (x.den : ℤ)
  obtain ⟨a, ha⟩ := den_is_square m e 5 Z he0 hco (by rw [hZ]; ring)
  have ha0 : a ≠ 0 := by rintro rfl; rw [ha] at he0; norm_num at he0
  have hxe : x = (m : ℚ) / e := (Rat.num_div_den x).symm
  have hea : (e : ℚ) = (a : ℚ) ^ 2 := by exact_mod_cast ha
  have hu0 : m - 5 * e ≠ 0 := by
    intro h0
    have hx5 : x = 5 := by
      rw [hxe]; have : (m : ℚ) = 5 * e := by exact_mod_cast (sub_eq_zero.1 h0)
      rw [this]; field_simp
    apply hy; have : y ^ 2 = 0 := by rw [h, hx5]; ring
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  obtain ⟨g, s, hg, hms⟩ := square_class_of_mul (m - 5 * e) (e * (m * (m + 5 * e))) Z 50 hu0
    (by rw [hZ]; ring) (by
      intro g h1 h2
      have hce : IsCoprime (m - 5 * e) e := by
        rw [show m - 5 * e = m + (-5) * e by ring]
        exact (IsCoprime.add_mul_right_left_iff).2 hco.symm
      have hge : IsCoprime g e := by
        obtain ⟨k, hk⟩ := h1; rw [hk] at hce; exact hce.of_mul_left_left
      have h3 : g ∣ m * (m + 5 * e) := hge.dvd_of_dvd_mul_left h2
      have h4 : g ∣ 50 * e ^ 2 := by
        have : 50 * e ^ 2 = m * (m + 5 * e) - (m - 5 * e) * (m + 10 * e) := by ring
        rw [this]; exact dvd_sub h3 (dvd_mul_of_dvd_left h1 _)
      exact (hge.pow_right (n := 2)).dvd_of_dvd_mul_right h4)
  have hs0 : s ≠ 0 := by rintro rfl; apply hu0; rcases hms with h' | h' <;> rw [h'] <;> ring
  have hx5e : x - 5 = ((m - 5 * e : ℤ) : ℚ) / e := by
    rw [hxe]; push_cast; field_simp
  rcases hms with h' | h'
  · refine ⟨g, hg, (s : ℚ) / a, div_ne_zero (by exact_mod_cast hs0) (by exact_mod_cast ha0), ?_⟩
    rw [hx5e, h', hea]; push_cast; field_simp
  · refine ⟨-g, (neg_dvd).2 hg, (s : ℚ) / a, div_ne_zero (by exact_mod_cast hs0) (by exact_mod_cast ha0), ?_⟩
    rw [hx5e, h', hea]; push_cast; field_simp

end E5Img

#print axioms E5Img.first_coord
#print axioms E5Img.second_coord
