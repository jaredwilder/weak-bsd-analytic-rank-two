import FearlessE2605Rank
namespace FearlessClose2605
open FearlessE2605 FearlessE2605.E2605D FearlessE2605Rank WeierstrassCurve WeierstrassCurve.Affine
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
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

/-! COWBOY R4 (GAP B2.3, the cut that makes |image| ≤ 16): the conic u² − 2v² = 2605 has NO rational
point (2605-adic descent: 2 is not a square mod 2605). Kills the class (1, 2) of the 2-descent of E2605. -/

namespace E2605Img

theorem clear (x y : ℚ) (h : y ^ 2 = x ^ 3 - 6786025 * x) :
    (y * (x.den : ℚ) ^ 2) ^ 2 = (((x.den : ℤ) * (x.num * ((x.num - 2605 * x.den) * (x.num + 2605 * x.den))) : ℤ) : ℚ) := by
  have he0 : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have hxe : x = (x.num : ℚ) / x.den := (Rat.num_div_den x).symm
  have key : ∀ M E : ℚ, E ≠ 0 → x = M / E → y ^ 2 * E ^ 3 = M ^ 3 - 6786025 * M * E ^ 2 := by
    intro M E hE hx
    rw [h, hx]; field_simp
  have h2 := key _ _ he0 hxe
  push_cast
  linear_combination (x.den : ℚ) * h2

theorem setup (x y : ℚ) (h : y ^ 2 = x ^ 3 - 6786025 * x) (hy : y ≠ 0) :
    x.num ≠ 0 ∧ 0 < (x.den : ℤ) ∧ IsCoprime (x.den : ℤ) x.num ∧
    ∃ Z : ℤ, Z ^ 2 = (x.den : ℤ) * (x.num * ((x.num - 2605 * x.den) * (x.num + 2605 * x.den))) := by
  have hx0 : x ≠ 0 := by
    rintro rfl; apply hy; have : y ^ 2 = 0 := by rw [h]; ring
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  refine ⟨Rat.num_ne_zero.2 hx0, by exact_mod_cast x.den_pos, ?_, ?_⟩
  · rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]; exact x.reduced
  · have hs : IsSquare ((((x.den : ℤ) * (x.num * ((x.num - 2605 * x.den) * (x.num + 2605 * x.den))) : ℤ)) : ℚ) :=
      ⟨y * (x.den : ℚ) ^ 2, by rw [← clear x y h]; ring⟩
    obtain ⟨Z, hZ⟩ := Rat.isSquare_intCast_iff.1 hs
    exact ⟨Z, by rw [hZ]; ring⟩

theorem first_coord (x y : ℚ) (h : y ^ 2 = x ^ 3 - 6786025 * x) (hy : y ≠ 0) :
    ∃ g : ℤ, g ∣ 6786025 ∧ ∃ r : ℚ, r ≠ 0 ∧ x = g * r ^ 2 := by
  obtain ⟨hm0, he0, hco, Z, hZ⟩ := setup x y h hy
  set m := x.num
  set e : ℤ := (x.den : ℤ)
  obtain ⟨a, ha⟩ := den_is_square m e 2605 Z he0 hco (by rw [hZ]; ring)
  have ha0 : a ≠ 0 := by rintro rfl; rw [ha] at he0; norm_num at he0
  obtain ⟨g, s, hg, hms⟩ := square_class_of_mul m (e * ((m - 2605 * e) * (m + 2605 * e))) Z 6786025 hm0
    (by rw [hZ]; ring) (by
      intro g h1 h2
      have hge : IsCoprime g e := by
        obtain ⟨k, hk⟩ := h1; have := hco.symm; rw [hk] at this; exact this.of_mul_left_left
      have h3 : g ∣ (m - 2605 * e) * (m + 2605 * e) := hge.dvd_of_dvd_mul_left h2
      have h4 : g ∣ 6786025 * e ^ 2 := by
        have : 6786025 * e ^ 2 = m * m - (m - 2605 * e) * (m + 2605 * e) := by ring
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

theorem second_coord (x y : ℚ) (h : y ^ 2 = x ^ 3 - 6786025 * x) (hy : y ≠ 0) :
    ∃ g : ℤ, g ∣ 13572050 ∧ ∃ r : ℚ, r ≠ 0 ∧ x - 2605 = g * r ^ 2 := by
  obtain ⟨hm0, he0, hco, Z, hZ⟩ := setup x y h hy
  set m := x.num
  set e : ℤ := (x.den : ℤ)
  obtain ⟨a, ha⟩ := den_is_square m e 2605 Z he0 hco (by rw [hZ]; ring)
  have ha0 : a ≠ 0 := by rintro rfl; rw [ha] at he0; norm_num at he0
  have hxe : x = (m : ℚ) / e := (Rat.num_div_den x).symm
  have hea : (e : ℚ) = (a : ℚ) ^ 2 := by exact_mod_cast ha
  have hu0 : m - 2605 * e ≠ 0 := by
    intro h0
    have hx2605 : x = 2605 := by
      rw [hxe]; have : (m : ℚ) = 2605 * e := by exact_mod_cast (sub_eq_zero.1 h0)
      rw [this]; field_simp
    apply hy; have : y ^ 2 = 0 := by rw [h, hx2605]; ring
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  obtain ⟨g, s, hg, hms⟩ := square_class_of_mul (m - 2605 * e) (e * (m * (m + 2605 * e))) Z 13572050 hu0
    (by rw [hZ]; ring) (by
      intro g h1 h2
      have hce : IsCoprime (m - 2605 * e) e := by
        rw [show m - 2605 * e = m + (-2605) * e by ring]
        exact (IsCoprime.add_mul_right_left_iff).2 hco.symm
      have hge : IsCoprime g e := by
        obtain ⟨k, hk⟩ := h1; rw [hk] at hce; exact hce.of_mul_left_left
      have h3 : g ∣ m * (m + 2605 * e) := hge.dvd_of_dvd_mul_left h2
      have h4 : g ∣ 13572050 * e ^ 2 := by
        have : 13572050 * e ^ 2 = m * (m + 2605 * e) - (m - 2605 * e) * (m + 5210 * e) := by ring
        rw [this]; exact dvd_sub h3 (dvd_mul_of_dvd_left h1 _)
      exact (hge.pow_right (n := 2)).dvd_of_dvd_mul_right h4)
  have hs0 : s ≠ 0 := by rintro rfl; apply hu0; rcases hms with h' | h' <;> rw [h'] <;> ring
  have hx2605e : x - 2605 = ((m - 2605 * e : ℤ) : ℚ) / e := by
    rw [hxe]; push_cast; field_simp
  rcases hms with h' | h'
  · refine ⟨g, hg, (s : ℚ) / a, div_ne_zero (by exact_mod_cast hs0) (by exact_mod_cast ha0), ?_⟩
    rw [hx2605e, h', hea]; push_cast; field_simp
  · refine ⟨-g, (neg_dvd).2 hg, (s : ℚ) / a, div_ne_zero (by exact_mod_cast hs0) (by exact_mod_cast ha0), ?_⟩
    rw [hx2605e, h', hea]; push_cast; field_simp

end E2605Img
theorem mod5_key : ∀ a b : ZMod 5, a ^ 2 = 2 * b ^ 2 → a = 0 ∧ b = 0 := by decide

theorem no_int_sol : ∀ (k : ℕ) (U V W : ℤ), W.natAbs = k → U ^ 2 - 2 * V ^ 2 = 2605 * W ^ 2 → W = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro U V W hk h
    by_contra hW
    have hz : ((U : ZMod 5)) ^ 2 = 2 * ((V : ZMod 5)) ^ 2 := by
      have := congrArg (fun z : ℤ => (z : ZMod 5)) h
      push_cast at this
      have h29 : ((5 : ℤ) : ZMod 5) = 0 := by decide
      simp only [Int.cast_ofNat] at h29
      rw [show ((2605 : ZMod 5)) = 0 from rfl, zero_mul, sub_eq_zero] at this
      exact this
    obtain ⟨hU, hV⟩ := mod5_key _ _ hz
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hU hV
    obtain ⟨U1, rfl⟩ := hU
    obtain ⟨V1, rfl⟩ := hV
    have h2 : 521 * W ^ 2 = 5 * (U1 ^ 2 - 2 * V1 ^ 2) := by
      have h' : (5 : ℤ) * (521 * W ^ 2) = 5 * (5 * (U1 ^ 2 - 2 * V1 ^ 2)) := by
        push_cast at h; linear_combination -h
      exact mul_left_cancel₀ (by norm_num) h'
    have h29W : (5 : ℤ) ∣ W := by
      have hd : (5 : ℤ) ∣ 521 * W ^ 2 := ⟨_, h2⟩
      have : (5 : ℤ) ∣ W ^ 2 := by
        rcases Int.Prime.dvd_mul (p := 5) (by norm_num) hd with h | h
        · norm_num at h
        · exact Int.natAbs_dvd_natAbs.mp (by simpa using h)
      exact Int.Prime.dvd_pow' (by norm_num) this
    obtain ⟨W1, rfl⟩ := h29W
    have h3 : U1 ^ 2 - 2 * V1 ^ 2 = 2605 * W1 ^ 2 := by
      have h' : (5 : ℤ) * (U1 ^ 2 - 2 * V1 ^ 2) = 5 * (2605 * W1 ^ 2) := by linear_combination -h2
      exact mul_left_cancel₀ (by norm_num) h'
    have hlt : W1.natAbs < k := by
      rw [← hk, Int.natAbs_mul]
      have : W1.natAbs ≠ 0 := by
        intro h0; apply hW; rw [Int.natAbs_eq_zero.1 h0]; ring
      simp; omega
    have := ih _ hlt U1 V1 W1 rfl h3
    apply hW; rw [this]; ring

theorem no_rat_conic (u v : ℚ) : u ^ 2 - 2 * v ^ 2 ≠ 2605 := by
  intro h
  set d : ℤ := (u.den : ℤ) * v.den with hd
  have hd0 : (d : ℚ) ≠ 0 := by rw [hd]; push_cast; exact mul_ne_zero (by exact_mod_cast u.den_nz) (by exact_mod_cast v.den_nz)
  have hu : u * d = (u.num * v.den : ℤ) := by
    rw [hd]; push_cast; rw [← mul_assoc, Rat.mul_den_eq_num]
  have hv : v * d = (v.num * u.den : ℤ) := by
    rw [hd]; push_cast; rw [mul_comm (u.den : ℚ), ← mul_assoc, Rat.mul_den_eq_num]
  have key : ((u.num * v.den : ℤ) : ℚ) ^ 2 - 2 * ((v.num * u.den : ℤ) : ℚ) ^ 2 = 2605 * (d : ℚ) ^ 2 := by
    rw [← hu, ← hv]; linear_combination (d : ℚ) ^ 2 * h
  have keyZ : (u.num * v.den) ^ 2 - 2 * (v.num * u.den) ^ 2 = 2605 * d ^ 2 := by exact_mod_cast key
  have := no_int_sol _ _ _ d rfl keyZ
  exact hd0 (by rw [this]; simp)





theorem bad_not_image (P : E2605R.E.Point) : δh P ≠ (E2605D.sq 1,E2605D.sq 2) := by
  intro h
  rcases P with _ | @⟨x,y,hP⟩
  · have hh := congrArg Prod.snd h
    change 0 = E2605D.sq 2 at hh
    have hs := sq_zero_imp 2 (by norm_num) hh.symm
    obtain ⟨r,hr,he⟩ := hs
    have : IsSquare (2:ℚ) := ⟨r,by simpa [pow_two] using he⟩
    norm_num at this
  · have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    change (if x=0 then E2605D.sq (-6786025) else E2605D.sq x) = E2605D.sq 1 at h1
    change (if x=2605 then E2605D.sq 13572050 else E2605D.sq (x-2605)) = E2605D.sq 2 at h2
    rw [sq_one'] at h1
    by_cases hx : x=0
    · rw [if_pos hx] at h1
      exact sq_neg_ne _ (by norm_num) h1
    rw [if_neg hx] at h1
    by_cases hx' : x=2605
    · rw [hx'] at h1
      exact sq_five_ne h1
    rw [if_neg hx'] at h2
    obtain ⟨u,hu,heu⟩ := sq_zero_imp x hx h1
    have hz : E2605D.sq ((x-2605)/2) = 0 := by
      have hh := sq_mul ((x-2605)/2) 2 (div_ne_zero (sub_ne_zero.mpr hx') (by norm_num)) (by norm_num)
      rw [div_mul_cancel₀ _ (by norm_num : (2:ℚ) ≠ 0),h2] at hh
      exact add_right_cancel (show E2605D.sq ((x-2605)/2)+E2605D.sq 2=0+E2605D.sq 2 by rw [← hh,zero_add])
    obtain ⟨v,hv,hev⟩ := sq_zero_imp _ (div_ne_zero (sub_ne_zero.mpr hx') (by norm_num)) hz
    exact no_rat_conic u v (by linear_combination -heu + 2*hev)

#print axioms E2605Img.first_coord
#print axioms E2605Img.second_coord
#print axioms no_rat_conic
#print axioms bad_not_image
end FearlessClose2605
