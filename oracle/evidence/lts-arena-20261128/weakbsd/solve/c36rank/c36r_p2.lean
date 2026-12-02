
namespace C36D

theorem dvd3_of_zmod {a : ℤ} (h : (a : ZMod 3) = 0) : (3:ℤ) ∣ a := by
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).1 h
  exact_mod_cast this

theorem three_q1 {m e n : ℤ} (hme : IsCoprime m e) (h : n ^ 2 = m ^ 4 - 3 * m ^ 2 * e ^ 2 + 3 * e ^ 4) :
    ¬ (3:ℤ) ∣ n := by
  intro h3n
  have hz := congrArg (Int.cast : ℤ → ZMod 3) h
  push_cast at hz
  have key : ∀ a b c : ZMod 3, a = 0 → a ^ 2 = b ^ 4 - 3 * b ^ 2 * c ^ 2 + 3 * c ^ 4 → b = 0 := by
    decide
  have hn0 : (n : ZMod 3) = 0 := by
    obtain ⟨k, rfl⟩ := h3n; push_cast; rw [show (3 : ZMod 3) = 0 by rfl]; ring
  have hm3 := dvd3_of_zmod (key _ _ _ hn0 hz)
  obtain ⟨m', rfl⟩ := hm3
  obtain ⟨n', rfl⟩ := h3n
  have h9 : 3 * e ^ 4 = 3 * (3 * (n' ^ 2 - 9 * m' ^ 4 + 3 * m' ^ 2 * e ^ 2)) := by linear_combination -h
  have he4 : (3:ℤ) ∣ e ^ 4 := ⟨_, mul_left_cancel₀ three_ne_zero h9⟩
  exact not_both3 hme (dvd_mul_right 3 m') (Int.prime_three.dvd_of_dvd_pow he4)

theorem three_q1p {M E N : ℤ} (hME : IsCoprime M E) (h : N ^ 2 = M ^ 4 + 6 * M ^ 2 * E ^ 2 - 3 * E ^ 4) :
    ¬ (3:ℤ) ∣ N := by
  intro h3n
  have hz := congrArg (Int.cast : ℤ → ZMod 3) h
  push_cast at hz
  have key : ∀ a b c : ZMod 3, a = 0 → a ^ 2 = b ^ 4 + 6 * b ^ 2 * c ^ 2 - 3 * c ^ 4 → b = 0 := by
    decide
  have hn0 : (N : ZMod 3) = 0 := by
    obtain ⟨k, rfl⟩ := h3n; push_cast; rw [show (3 : ZMod 3) = 0 by rfl]; ring
  have hm3 := dvd3_of_zmod (key _ _ _ hn0 hz)
  obtain ⟨m', rfl⟩ := hm3
  obtain ⟨n', rfl⟩ := h3n
  have h9 : 3 * E ^ 4 = 3 * (3 * (9 * m' ^ 4 + 6 * m' ^ 2 * E ^ 2 - n' ^ 2)) := by linear_combination h
  have he4 : (3:ℤ) ∣ E ^ 4 := ⟨_, mul_left_cancel₀ three_ne_zero h9⟩
  exact not_both3 hME (dvd_mul_right 3 m') (Int.prime_three.dvd_of_dvd_pow he4)

theorem cop1 {u v m e n : ℤ} (hme : IsCoprime m e) (h3 : ¬ (3:ℤ) ∣ n)
    (hd : v - u = m ^ 2 - 6 * e ^ 2) (hs : u + v = n) (hp : u * v = 3 * e ^ 4) (he : e ≠ 0) :
    IsCoprime u v := by
  apply isCoprime_of_prime_dvd
  · rintro ⟨rfl, rfl⟩
    have : e ^ 4 = 0 := by linarith
    exact he (pow_eq_zero_iff (by norm_num) |>.1 this)
  · intro p hq hpu hpv
    have hpn : p ∣ n := hs ▸ dvd_add hpu hpv
    have hpe4 : p ∣ 3 * e ^ 4 := hp ▸ dvd_mul_of_dvd_left hpu v
    rcases hq.dvd_or_dvd hpe4 with h | h
    · have : IsCoprime (3:ℤ) n := (Int.prime_three.irreducible.coprime_iff_not_dvd).2 h3
      exact hq.not_isUnit (this.isUnit_of_dvd' h hpn)
    · have hpe := hq.dvd_of_dvd_pow h
      have hpm2 : p ∣ m ^ 2 := by
        have : m ^ 2 = (v - u) + 6 * e ^ 2 := by linarith
        rw [this]; exact dvd_add (dvd_sub hpv hpu) (Dvd.dvd.mul_left (dvd_pow hpe two_ne_zero) 6)
      exact hq.not_isUnit (hme.isUnit_of_dvd' (hq.dvd_of_dvd_pow hpm2) hpe)

theorem cop2 {u v M E N : ℤ} (hME : IsCoprime M E) (h3 : ¬ (3:ℤ) ∣ N)
    (hs : u + v = M ^ 2 + 3 * E ^ 2) (hd : (v - u) ^ 2 = N ^ 2) (hp : u * v = 3 * E ^ 4) (hE : E ≠ 0) :
    IsCoprime u v := by
  apply isCoprime_of_prime_dvd
  · rintro ⟨rfl, rfl⟩
    have : E ^ 4 = 0 := by linarith
    exact hE (pow_eq_zero_iff (by norm_num) |>.1 this)
  · intro p hq hpu hpv
    have hpN : p ∣ N := hq.dvd_of_dvd_pow (hd ▸ dvd_pow (dvd_sub hpv hpu) two_ne_zero)
    have hpe4 : p ∣ 3 * E ^ 4 := hp ▸ dvd_mul_of_dvd_left hpu v
    rcases hq.dvd_or_dvd hpe4 with h | h
    · have : IsCoprime (3:ℤ) N := (Int.prime_three.irreducible.coprime_iff_not_dvd).2 h3
      exact hq.not_isUnit (this.isUnit_of_dvd' h hpN)
    · have hpe := hq.dvd_of_dvd_pow h
      have hpm2 : p ∣ M ^ 2 := by
        have : M ^ 2 = (u + v) - 3 * E ^ 2 := by linarith
        rw [this]; exact dvd_sub (dvd_add hpu hpv) (Dvd.dvd.mul_left (dvd_pow hpe two_ne_zero) 3)
      exact hq.not_isUnit (hME.isUnit_of_dvd' (hq.dvd_of_dvd_pow hpm2) hpe)

theorem e3 {e r s : ℤ} (hf : e ^ 2 = r ^ 2 * s ^ 2) (h : (3:ℤ) ∣ s ∨ (3:ℤ) ∣ r) : (3:ℤ) ∣ e := by
  apply Int.prime_three.dvd_of_dvd_pow (n := 2)
  rw [hf]
  rcases h with h | h
  · exact Dvd.dvd.mul_left (dvd_pow h two_ne_zero) _
  · exact Dvd.dvd.mul_right (dvd_pow h two_ne_zero) _

theorem core1 {u v m e n : ℤ} (hme : IsCoprime m e) (h3 : ¬ (3:ℤ) ∣ n)
    (hd : v - u = m ^ 2 - 6 * e ^ 2) (hs : u + v = n) (hp : u * v = 3 * e ^ 4) (he : e ≠ 0) :
    ∃ a b, IsCoprime a b ∧ m ^ 2 = a ^ 4 + 6 * a ^ 2 * b ^ 2 - 3 * b ^ 4 ∧ e ^ 2 = a ^ 2 * b ^ 2 := by
  obtain ⟨r, s, hrs, hf2, hh⟩ := H3 (cop1 hme h3 hd hs hp he) he hp
  have hm : m ^ 2 = v - u + 6 * (r ^ 2 * s ^ 2) := by rw [← hf2]; linarith
  rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨s, r, hrs.symm, by rw [hm, h1, h2]; ring, by rw [hf2]; ring⟩
  · exfalso
    have hz := congrArg (Int.cast : ℤ → ZMod 3)
      (show m ^ 2 = -s ^ 4 + 3 * r ^ 4 + 6 * r ^ 2 * s ^ 2 by rw [hm, h1, h2]; ring)
    push_cast at hz
    have key : ∀ a b c : ZMod 3, a ^ 2 = -b ^ 4 + 3 * c ^ 4 + 6 * c ^ 2 * b ^ 2 → a = 0 ∧ b = 0 := by
      decide
    obtain ⟨hm0, hs0⟩ := key _ _ _ hz
    exact not_both3 hme (dvd3_of_zmod hm0) (e3 hf2 (Or.inl (dvd3_of_zmod hs0)))
  · exfalso
    have hz := congrArg (Int.cast : ℤ → ZMod 3)
      (show m ^ 2 = -r ^ 4 + 3 * s ^ 4 + 6 * s ^ 2 * r ^ 2 by rw [hm, h1, h2]; ring)
    push_cast at hz
    have key : ∀ a b c : ZMod 3, a ^ 2 = -b ^ 4 + 3 * c ^ 4 + 6 * c ^ 2 * b ^ 2 → a = 0 ∧ b = 0 := by
      decide
    obtain ⟨hm0, hs0⟩ := key _ _ _ hz
    exact not_both3 hme (dvd3_of_zmod hm0) (e3 hf2 (Or.inr (dvd3_of_zmod hs0)))
  · exact ⟨r, s, hrs, by rw [hm, h1, h2]; ring, hf2⟩

theorem core2 {u v M E N : ℤ} (hME : IsCoprime M E) (h3 : ¬ (3:ℤ) ∣ N)
    (hs : u + v = M ^ 2 + 3 * E ^ 2) (hd : (v - u) ^ 2 = N ^ 2) (hp : u * v = 3 * E ^ 4) (hE : E ≠ 0) :
    ∃ a b, IsCoprime a b ∧ M ^ 2 = a ^ 4 - 3 * a ^ 2 * b ^ 2 + 3 * b ^ 4 ∧ E ^ 2 = a ^ 2 * b ^ 2 := by
  obtain ⟨r, s, hrs, hf2, hh⟩ := H3 (cop2 hME h3 hs hd hp hE) hE hp
  have hE2 : 0 < E ^ 2 := by positivity
  have hM : M ^ 2 = u + v - 3 * (r ^ 2 * s ^ 2) := by rw [← hf2]; linarith
  rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨s, r, hrs.symm, by rw [hM, h1, h2]; ring, by rw [hf2]; ring⟩
  · exfalso; rw [h1, h2] at hs; nlinarith [sq_nonneg M, pow_two_nonneg (r ^ 2), pow_two_nonneg (s ^ 2)]
  · exact ⟨r, s, hrs, by rw [hM, h1, h2]; ring, hf2⟩
  · exfalso; rw [h1, h2] at hs; nlinarith [sq_nonneg M, pow_two_nonneg (r ^ 2), pow_two_nonneg (s ^ 2)]

end C36D
