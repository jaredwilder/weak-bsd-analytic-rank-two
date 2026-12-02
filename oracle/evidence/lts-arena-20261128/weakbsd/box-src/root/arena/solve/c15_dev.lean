import FormalConjectures.WeakBSDPriv.E32Close

namespace C36D

theorem sqc {a b c : ℤ} (h : IsCoprime a b) (e : a * b = c ^ 2) : ∃ a0, a = a0 ^ 2 ∨ a = -a0 ^ 2 :=
  Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp h) e

theorem not_both3 {a b : ℤ} (h : IsCoprime a b) (ha : (3:ℤ) ∣ a) (hb : (3:ℤ) ∣ b) : False := by
  have := Int.isUnit_iff.mp (h.isUnit_of_dvd' ha hb)
  omega

theorem sq_eq_sq_nonneg {a b : ℤ} (h : (a ^ 2) ^ 2 = (b ^ 2) ^ 2) : a ^ 2 = b ^ 2 := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
  · exact h
  · nlinarith [sq_nonneg a, sq_nonneg b]

/-- fourth-power split of a coprime product -/
theorem H4 {a b f : ℤ} (hc : IsCoprime a b) (hf : f ≠ 0) (h : a * b = f ^ 4) :
    ∃ r s, IsCoprime r s ∧ f ^ 2 = r ^ 2 * s ^ 2 ∧
      ((a = r ^ 4 ∧ b = s ^ 4) ∨ (a = -r ^ 4 ∧ b = -s ^ 4)) := by
  have hf4 : 0 < f ^ 4 := by positivity
  obtain ⟨a0, ha⟩ := sqc hc (c := f ^ 2) (by rw [h]; ring)
  obtain ⟨b0, hb⟩ := sqc hc.symm (c := f ^ 2) (by rw [mul_comm, h]; ring)
  have hab0 : IsCoprime a0 b0 := by
    apply IsCoprime.of_isCoprime_of_dvd_right (IsCoprime.of_isCoprime_of_dvd_left hc _)
    · rcases hb with hb | hb <;> rw [hb] <;> simp [pow_two]
    · rcases ha with ha | ha <;> rw [ha] <;> simp [pow_two]
  -- same sign
  have key : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ a = ε * a0 ^ 2 ∧ b = ε * b0 ^ 2 := by
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact ⟨1, Or.inl rfl, by rw [ha]; ring, by rw [hb]; ring⟩
    · exfalso; rw [ha, hb] at h; nlinarith [sq_nonneg a0, sq_nonneg b0, mul_nonneg (sq_nonneg a0) (sq_nonneg b0)]
    · exfalso; rw [ha, hb] at h; nlinarith [sq_nonneg a0, sq_nonneg b0, mul_nonneg (sq_nonneg a0) (sq_nonneg b0)]
    · exact ⟨-1, Or.inr rfl, by rw [ha]; ring, by rw [hb]; ring⟩
  obtain ⟨ε, hε, ha', hb'⟩ := key
  have hp : (a0 * b0) ^ 2 = (f ^ 2) ^ 2 := by
    have : a * b = ε ^ 2 * (a0 * b0) ^ 2 := by rw [ha', hb']; ring
    have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
    rw [hε2, one_mul, h] at this; rw [← this]; ring
  -- a0 b0 = ± f^2
  obtain ⟨c0, hc0, hcb⟩ : ∃ c0 : ℤ, a0 * c0 = (f) ^ 2 ∧ (c0 = b0 ∨ c0 = -b0) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hp with h1 | h1
    · exact ⟨b0, by linear_combination h1, Or.inl rfl⟩
    · exact ⟨-b0, by linear_combination -h1, Or.inr rfl⟩
  have hcop2 : IsCoprime a0 c0 := by
    rcases hcb with rfl | rfl
    · exact hab0
    · exact hab0.neg_right
  obtain ⟨r, hr⟩ := sqc hcop2 hc0
  obtain ⟨s, hs⟩ := sqc hcop2.symm (c := f) (by rw [mul_comm]; exact hc0)
  have hr4 : a0 ^ 2 = r ^ 4 := by rcases hr with hr | hr <;> rw [hr] <;> ring
  have hs4 : b0 ^ 2 = s ^ 4 := by
    have : c0 ^ 2 = b0 ^ 2 := by rcases hcb with rfl | rfl <;> ring
    rw [← this]; rcases hs with hs | hs <;> rw [hs] <;> ring
  have hrs : IsCoprime r s := by
    refine (hcop2.of_isCoprime_of_dvd_left ?_).of_isCoprime_of_dvd_right ?_
    · rcases hr with hr | hr <;> rw [hr] <;> simp [pow_two]
    · rcases hs with hs | hs <;> rw [hs] <;> simp [pow_two]
  refine ⟨r, s, hrs, ?_, ?_⟩
  · have : (a0 * b0) ^ 2 = (r * s) ^ 4 := by rw [mul_pow, mul_pow, hr4, hs4]
    rw [this] at hp
    rw [← mul_pow]
    exact sq_eq_sq_nonneg (by linear_combination -hp)
  · rcases hε with rfl | rfl
    · left; constructor <;> [rw [ha', hr4]; rw [hb', hs4]] <;> ring
    · right; constructor <;> [rw [ha', hr4]; rw [hb', hs4]] <;> ring

theorem H3 {u v f : ℤ} (hc : IsCoprime u v) (hf : f ≠ 0) (h : u * v = 3 * f ^ 4) :
    ∃ r s, IsCoprime r s ∧ f ^ 2 = r ^ 2 * s ^ 2 ∧
      ((u = 3 * r ^ 4 ∧ v = s ^ 4) ∨ (u = -3 * r ^ 4 ∧ v = -s ^ 4) ∨
       (u = r ^ 4 ∧ v = 3 * s ^ 4) ∨ (u = -r ^ 4 ∧ v = -3 * s ^ 4)) := by
  have h3 : (3:ℤ) ∣ u * v := ⟨f ^ 4, h⟩
  rcases Int.prime_three.dvd_or_dvd h3 with ⟨u', rfl⟩ | ⟨v', rfl⟩
  · obtain ⟨r, s, hrs, hf2, hh⟩ := H4 (a := u') (b := v) hc.of_mul_left_right hf
      (by linarith [h])
    refine ⟨r, s, hrs, hf2, ?_⟩
    rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨by rw [h1], h2⟩
    · right; left; exact ⟨by rw [h1]; ring, h2⟩
  · obtain ⟨r, s, hrs, hf2, hh⟩ := H4 (a := u) (b := v') hc.of_mul_right_right hf
      (by linarith [h])
    refine ⟨r, s, hrs, hf2, ?_⟩
    rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right; right; left; exact ⟨h1, by rw [h2]⟩
    · right; right; right; exact ⟨h1, by rw [h2]; ring⟩

end C36D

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

namespace C36D

theorem s2 {M E N : ℤ} (hME : IsCoprime M E) (hE : E ≠ 0)
    (h : N ^ 2 = M ^ 4 + 6 * M ^ 2 * E ^ 2 - 3 * E ^ 4) :
    ∃ a b, IsCoprime a b ∧ M ^ 2 = a ^ 4 - 3 * a ^ 2 * b ^ 2 + 3 * b ^ 4 ∧ E ^ 2 = a ^ 2 * b ^ 2 := by
  have hz := congrArg (Int.cast : ℤ → ZMod 2) h
  push_cast at hz
  have key : ∀ a b c : ZMod 2, c ^ 2 = a ^ 4 + 6 * a ^ 2 * b ^ 2 - 3 * b ^ 4 → c = a ^ 2 + 3 * b ^ 2 := by
    decide
  have h2 : ((N : ℤ) : ZMod 2) = ((M ^ 2 + 3 * E ^ 2 : ℤ) : ZMod 2) := by
    push_cast; exact key _ _ _ hz
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).1 h2
  have e1 : 2 * k = (M ^ 2 + 3 * E ^ 2) - N := by push_cast at hk; linarith
  have hp4 : 4 * (k * (k + N)) = 4 * (3 * E ^ 4) := by
    linear_combination (2 * k + (M ^ 2 + 3 * E ^ 2) - N + 2 * N) * e1 - h
  exact core2 hME (three_q1p hME h) (u := k) (v := k + N) (by linarith) (by ring)
    (mul_left_cancel₀ (by norm_num) hp4) hE

theorem s1pre {m e n : ℤ} (hme : IsCoprime m e) (he : e ≠ 0)
    (h : n ^ 2 = m ^ 4 - 3 * m ^ 2 * e ^ 2 + 3 * e ^ 4) :
    ∃ a b m', IsCoprime a b ∧ m' ^ 2 = a ^ 4 + 6 * a ^ 2 * b ^ 2 - 3 * b ^ 4 ∧
      ((m' ^ 2 = 4 * m ^ 2 ∧ e ^ 2 = a ^ 2 * b ^ 2) ∨ (m' ^ 2 = m ^ 2 ∧ e ^ 2 = 4 * (a ^ 2 * b ^ 2))) := by
  have h3 := three_q1 hme h
  rcases Int.emod_two_eq_zero_or_one e with hev | hod
  · obtain ⟨f, rfl⟩ : (2:ℤ) ∣ e := Int.dvd_of_emod_eq_zero hev
    have hf : f ≠ 0 := by rintro rfl; simp at he
    have hz := congrArg (Int.cast : ℤ → ZMod 2) h
    push_cast at hz
    have key : ∀ a b c : ZMod 2, a ^ 2 = b ^ 4 - 3 * b ^ 2 * (2 * c) ^ 2 + 3 * (2 * c) ^ 4 →
        b ^ 2 - 6 * c ^ 2 = a := by decide
    have h2 : ((m ^ 2 - 6 * f ^ 2 : ℤ) : ZMod 2) = ((n : ℤ) : ZMod 2) := by
      push_cast; exact key _ _ _ hz
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).1 h2
    have e1 : 2 * k = n - (m ^ 2 - 6 * f ^ 2) := by push_cast at hk; linarith
    have hp4 : 4 * (k * (k + (m ^ 2 - 6 * f ^ 2))) = 4 * (3 * f ^ 4) := by
      linear_combination (2 * k + n - (m ^ 2 - 6 * f ^ 2) + 2 * (m ^ 2 - 6 * f ^ 2)) * e1 + h
    obtain ⟨a, b, hab, hm, hfab⟩ := core1 (u := k) (v := k + (m ^ 2 - 6 * f ^ 2)) (n := n)
      hme.of_mul_right_right h3 (by ring) (by linarith) (mul_left_cancel₀ (by norm_num) hp4) hf
    exact ⟨a, b, m, hab, hm, Or.inr ⟨rfl, by rw [mul_pow, hfab]; ring⟩⟩
  · have h2e : IsCoprime (2:ℤ) e :=
      (Int.prime_two.irreducible.coprime_iff_not_dvd).2 (by omega)
    have h34 : ¬ (3:ℤ) ∣ 4 * n := by
      intro hd
      rcases Int.prime_three.dvd_or_dvd hd with hd | hd
      · norm_num at hd
      · exact h3 hd
    obtain ⟨a, b, hab, hm, hfab⟩ := core1 (u := 2 * n - (2 * m ^ 2 - 3 * e ^ 2))
      (v := 2 * n + (2 * m ^ 2 - 3 * e ^ 2)) (m := 2 * m) (n := 4 * n)
      (h2e.mul_left hme) h34 (by ring) (by ring) (by linear_combination 4 * h) he
    exact ⟨a, b, 2 * m, hab, hm, Or.inl ⟨by ring, hfab⟩⟩

theorem pm1 {b : ℤ} (hb : b ≠ 0) (h : 0 ≤ 1 + 6 * b ^ 2 - 3 * b ^ 4) : b ^ 2 = 1 := by
  have hb1 : |b| ≤ 1 := by
    by_contra hc
    push_neg at hc
    have : 4 ≤ b ^ 2 := by nlinarith [sq_abs b, abs_nonneg b]
    nlinarith
  have := abs_le.mp hb1
  have : b = 1 ∨ b = -1 := by omega
  rcases this with rfl | rfl <;> norm_num

theorem two_le_sq {a : ℤ} (ha : a ≠ 0) (h1 : a ^ 2 ≠ 1) : 2 ≤ a ^ 2 := by
  have : 0 < a ^ 2 := by positivity
  have : 1 ≤ a ^ 2 := this
  exact lt_of_le_of_ne this (Ne.symm h1)

theorem s1 {m e n : ℤ} (hme : IsCoprime m e) (he : e ≠ 0)
    (h : n ^ 2 = m ^ 4 - 3 * m ^ 2 * e ^ 2 + 3 * e ^ 4) :
    m ^ 2 = e ^ 2 ∨ ∃ s r N : ℤ, IsCoprime s r ∧ N ^ 2 = s ^ 4 + 6 * s ^ 2 * r ^ 2 - 3 * r ^ 4 ∧
      r ≠ 0 ∧ r ^ 2 < e ^ 2 ∧ s ^ 2 ≠ 1 := by
  obtain ⟨a, b, m', hab, hm', hc⟩ := s1pre hme he h
  have he2 : 0 < e ^ 2 := by positivity
  have hab0 : a ≠ 0 ∧ b ≠ 0 := by
    constructor <;> rintro rfl <;> rcases hc with ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp at h2 <;> simp [h2] at he2
  by_cases ha1 : a ^ 2 = 1
  · left
    have hb := pm1 hab0.2 (by rw [show (1:ℤ) = a ^ 4 by nlinarith [ha1]] ; nlinarith [sq_nonneg m', ha1])
    have hm4 : m' ^ 2 = 4 := by
      rw [hm', show a ^ 4 = (a ^ 2) ^ 2 by ring, show b ^ 4 = (b ^ 2) ^ 2 by ring, ha1, hb]; norm_num
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2, ha1, hb]; linarith
    · rw [h2, ha1, hb]; linarith
  · right
    have h2a := two_le_sq hab0.1 ha1
    have hb2 : 0 < b ^ 2 := by have := hab0.2; positivity
    refine ⟨a, b, m', hab, ?_, hab0.2, ?_, ha1⟩
    · rw [← hm']
    · rcases hc with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> nlinarith

theorem q1_desc : ∀ k : ℕ, ∀ m e n : ℤ, e.natAbs = k → e ≠ 0 → IsCoprime m e →
    n ^ 2 = m ^ 4 - 3 * m ^ 2 * e ^ 2 + 3 * e ^ 4 → m ^ 2 = e ^ 2 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro m e n hk he hme h
  rcases s1 hme he h with h1 | ⟨s, r, N, hsr, hN, hr0, hlt, hs1⟩
  · exact h1
  exfalso
  obtain ⟨a, b, hab, hs2, hr2⟩ := s2 hsr hr0 hN
  have hb0 : b ≠ 0 := by rintro rfl; simp at hr2; exact hr0 hr2
  have ha0 : a ≠ 0 := by rintro rfl; simp at hr2; exact hr0 hr2
  have ha1 : 1 ≤ a ^ 2 := by have : 0 < a ^ 2 := by positivity
                             exact this
  have hble : b ^ 2 ≤ r ^ 2 := by rw [hr2]; nlinarith [sq_nonneg b]
  have hlt' : b.natAbs < k := by rw [← hk]; exact Int.natAbs_lt_iff_sq_lt.2 (by linarith)
  have hab2 := ih _ hlt' a b s rfl hb0 hab hs2
  have hu : IsUnit a := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hab2 with h' | h'
    · exact hab.isUnit_of_dvd' dvd_rfl (by rw [h'])
    · exact hab.isUnit_of_dvd' dvd_rfl (by rw [h']; exact neg_dvd.2 dvd_rfl)
  have ha2 : a ^ 2 = 1 := by
    rcases Int.isUnit_iff.1 hu with rfl | rfl <;> norm_num
  apply hs1
  rw [hs2, show a ^ 4 = (a ^ 2) ^ 2 by ring, show b ^ 4 = (b ^ 2) ^ 2 by ring, ← hab2, ha2]; norm_num

end C36D

namespace C36D

theorem rat_sq_ne_three (r : ℚ) : r ^ 2 ≠ 3 := by
  intro h
  have hs : Real.sqrt ((3:ℕ) : ℝ) = ((|r| : ℚ) : ℝ) := by
    rw [show ((3:ℕ):ℝ) = ((r ^ 2 : ℚ) : ℝ) by rw [h]; norm_num]
    push_cast
    rw [Real.sqrt_sq_eq_abs]
  exact Nat.prime_three.irrational_sqrt ⟨|r|, hs.symm⟩

/-- integer quartic over ℚ: u⁴ - 3u² + 3 = T² forces u² = 1 -/
theorem rat_quartic (u T : ℚ) (h : u ^ 4 - 3 * u ^ 2 + 3 = T ^ 2) : u ^ 2 = 1 := by
  set m : ℤ := u.num
  set e : ℤ := (u.den : ℤ)
  have he : (e : ℚ) ≠ 0 := by simp [e]
  have he0 : e ≠ 0 := by exact_mod_cast he
  have hu : u = (m : ℚ) / e := (Rat.num_div_den u).symm
  have hkey : (T * (e : ℚ) ^ 2) ^ 2 = (m : ℚ) ^ 4 - 3 * (m : ℚ) ^ 2 * (e : ℚ) ^ 2 + 3 * (e : ℚ) ^ 4 := by
    rw [hu] at h; field_simp at h; linear_combination -h
  obtain ⟨n, hn⟩ := rat_sq_int_is_int (T * (e : ℚ) ^ 2) (m ^ 4 - 3 * m ^ 2 * e ^ 2 + 3 * e ^ 4)
    (by rw [hkey]; push_cast; ring)
  have hint : n ^ 2 = m ^ 4 - 3 * m ^ 2 * e ^ 2 + 3 * e ^ 4 := by
    have : ((n ^ 2 : ℤ) : ℚ) = ((m ^ 4 - 3 * m ^ 2 * e ^ 2 + 3 * e ^ 4 : ℤ) : ℚ) := by
      push_cast; rw [hn, hkey]
    exact_mod_cast this
  have hcop : IsCoprime m e := Int.isCoprime_iff_gcd_eq_one.mpr u.reduced
  have hme := q1_desc _ m e n rfl he0 hcop hint
  rw [hu, div_pow]
  have : ((m : ℚ)) ^ 2 = (e : ℚ) ^ 2 := by exact_mod_cast hme
  rw [this, div_self (pow_ne_zero 2 he)]

theorem quart_id {P Q R : ℚ} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (key : (P ^ 4 - 12 * Q * P ^ 2 + 48 * Q ^ 2) * P ^ 2 = R ^ 2) :
    (P ^ 2 / (4 * Q)) ^ 2 - 3 * (P ^ 2 / (4 * Q)) + 3 = (R / (4 * Q * P)) ^ 2 := by
  rw [← sub_eq_zero]
  have : (P ^ 2 / (4 * Q)) ^ 2 - 3 * (P ^ 2 / (4 * Q)) + 3 - (R / (4 * Q * P)) ^ 2 =
      ((P ^ 4 - 12 * Q * P ^ 2 + 48 * Q ^ 2) * P ^ 2 - R ^ 2) / (16 * Q ^ 2 * P ^ 2) := by
    field_simp; ring
  rw [this, key, sub_self, zero_div]

theorem rat_points (x y : ℚ) (h : y ^ 2 = x ^ 3 + 1) :
    (x = -1 ∧ y = 0) ∨ (x = 0 ∧ (y = 1 ∨ y = -1)) ∨ (x = 2 ∧ (y = 3 ∨ y = -3)) := by
  by_cases hy : y = 0
  · left; refine ⟨?_, hy⟩
    subst hy
    have : (x + 1) * ((x - 1/2) ^ 2 + 3/4) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h1 | h1
    · linarith
    · nlinarith [sq_nonneg (x - 1/2)]
  · right
    have hP : x ^ 2 + 2 * x - 2 ≠ 0 := by
      intro h0; exact rat_sq_ne_three (x + 1) (by linear_combination h0)
    have hQ : x ^ 3 + 1 ≠ 0 := by rw [← h]; positivity
    set S : ℚ := (x ^ 2 + 2 * x - 2) / (2 * y) with hS
    have hS2 : S ^ 2 = (x ^ 2 + 2 * x - 2) ^ 2 / (4 * (x ^ 3 + 1)) := by
      rw [hS, div_pow, mul_pow, h]; ring
    have hq : S ^ 4 - 3 * S ^ 2 + 3 =
        ((x ^ 6 + 20 * x ^ 3 - 8) / (4 * (x ^ 3 + 1) * (x ^ 2 + 2 * x - 2))) ^ 2 := by
      rw [show S ^ 4 = (S ^ 2) ^ 2 by ring, hS2]
      exact quart_id hP hQ (by ring)
    have h1 := rat_quartic S _ hq
    rw [hS2, div_eq_one_iff_eq (by positivity)] at h1
    have hx : x * ((x - 2) * ((x + 1) ^ 2 + 3)) = 0 := by linear_combination h1
    rcases mul_eq_zero.1 hx with h0 | h0
    · left; refine ⟨h0, ?_⟩
      subst h0
      have : (y - 1) * (y + 1) = 0 := by linear_combination h
      rcases mul_eq_zero.1 this with h2 | h2
      · left; linarith
      · right; linarith
    · rcases mul_eq_zero.1 h0 with h0 | h0
      · right
        have hx2 : x = 2 := by linarith
        refine ⟨hx2, ?_⟩
        subst hx2
        have : (y - 3) * (y + 3) = 0 := by linear_combination h
        rcases mul_eq_zero.1 this with h2 | h2
        · left; linarith
        · right; linarith
      · exfalso; nlinarith [sq_nonneg (x + 1)]

end C36D

namespace C36R
open WeierstrassCurve WeierstrassCurve.Affine

def E : WeierstrassCurve.Affine ℚ := (⟨0, 0, 0, 0, 1⟩ : WeierstrassCurve ℚ).toAffine

instance : (⟨0, 0, 0, 0, 1⟩ : WeierstrassCurve ℚ).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]; norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

/-- the six rational points of 36a1 -/
def S : Finset (Option (ℚ × ℚ)) :=
  {none, some (-1, 0), some (0, 1), some (0, -1), some (2, 3), some (2, -3)}

def g : E.Point → {o : Option (ℚ × ℚ) // o ∈ S}
  | .zero => ⟨none, by simp [S]⟩
  | @Point.some _ _ _ x y h => ⟨some (x, y), by
      have he := (WeierstrassCurve.Affine.equation_iff _ _).1 h.1
      simp [E] at he
      rcases C36D.rat_points x y (by linear_combination he) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> simp [S]⟩

theorem g_inj : Function.Injective g := by
  intro P Q hPQ
  rcases P with _ | ⟨x, y, h⟩ <;> rcases Q with _ | ⟨x', y', h'⟩
  · rfl
  · exact absurd (congrArg Subtype.val hPQ) (by simp [g])
  · exact absurd (congrArg Subtype.val hPQ) (by simp [g])
  · simp only [g, Subtype.mk.injEq, Option.some.injEq, Prod.mk.injEq] at hPQ
    obtain ⟨rfl, rfl⟩ := hPQ
    rfl

instance : Finite E.Point := Finite.of_injective g g_inj

/-- every rational point of y² = x³ + 1 is torsion -/
theorem isOfFinOrder (P : E.Point) : IsOfFinAddOrder P := isOfFinAddOrder_of_finite P

/-- **Rank 0 of 36a1** (y² = x³ + 1) in Mathlib's own Point group. -/
theorem rank_zero : Module.finrank ℤ E.Point = 0 := by
  apply Module.finrank_eq_zero_of_rank_eq_zero
  rw [rank_eq_zero_iff]
  intro P
  refine ⟨(addOrderOf P : ℤ), ?_, ?_⟩
  · exact_mod_cast (addOrderOf_pos P).ne'
  · rw [natCast_zsmul]; exact addOrderOf_nsmul_eq_zero P
end C36R


namespace C27R
open WeierstrassCurve WeierstrassCurve.Affine

theorem int_root (q : ℚ) (a c : ℤ) (h : q ^ 3 + a * q ^ 2 + c = 0) : ∃ n : ℤ, (n : ℚ) = q := by
  have e : (q.num : ℚ) = q * q.den := (Rat.mul_den_eq_num q).symm
  have hz : ((q.num ^ 3 + a * q.num ^ 2 * q.den + c * q.den ^ 3 : ℤ) : ℚ) = 0 := by
    push_cast; rw [e]; linear_combination (q.den : ℚ) ^ 3 * h
  have hz' : q.num ^ 3 + a * q.num ^ 2 * q.den + c * q.den ^ 3 = 0 := by exact_mod_cast hz
  have hd : (q.den : ℤ) ∣ q.num ^ 3 :=
    ⟨-(a * q.num ^ 2 + c * (q.den : ℤ) ^ 2), by linear_combination hz'⟩
  have cop : IsCoprime (q.den : ℤ) q.num := (show IsCoprime q.num (q.den : ℤ) from Int.isCoprime_iff_gcd_eq_one.mpr q.reduced).symm
  have hu := cop.pow_right (n := 3) |>.isUnit_of_dvd' dvd_rfl hd
  have h1 : q.den = 1 := by
    rcases Int.isUnit_iff.1 hu with h | h
    · exact_mod_cast h
    · have : (0:ℤ) < q.den := by exact_mod_cast q.den_pos
      omega
  exact ⟨q.num, Rat.den_eq_one_iff q |>.1 h1⟩

theorem no108 (x : ℚ) (h : x ^ 3 - 108 = 0) : False := by
  obtain ⟨n, rfl⟩ := int_root x 0 (-108) (by push_cast; linear_combination h)
  have hn : n ^ 3 = 108 := by exact_mod_cast (show ((n ^ 3 : ℤ) : ℚ) = 108 by push_cast; linarith)
  have h0 : 0 < n := by by_contra hc; push_neg at hc; nlinarith [sq_nonneg n]
  have h5 : n < 5 := by by_contra hc; push_neg at hc; nlinarith [sq_nonneg n]
  interval_cases n <;> omega

theorem no18 (x : ℚ) (h : x ^ 3 - 18 * x ^ 2 - 108 = 0) : False := by
  obtain ⟨n, rfl⟩ := int_root x (-18) (-108) (by push_cast; linear_combination h)
  have hn : n ^ 3 - 18 * n ^ 2 - 108 = 0 := by
    exact_mod_cast (show ((n ^ 3 - 18 * n ^ 2 - 108 : ℤ) : ℚ) = 0 by push_cast; linarith)
  have h0 : 0 < n := by by_contra hc; push_neg at hc; nlinarith [sq_nonneg n]
  have h5 : n < 19 := by by_contra hc; push_neg at hc; nlinarith [sq_nonneg n]
  interval_cases n <;> omega

theorem rat_points (x y : ℚ) (h : y ^ 2 = x ^ 3 - 27) : x = 3 ∧ y = 0 := by
  by_cases hy : y = 0
  · refine ⟨?_, hy⟩
    subst hy
    have : (x - 3) * ((x + 3/2) ^ 2 + 27/4) = 0 := by linear_combination -h
    rcases mul_eq_zero.1 this with h1 | h1
    · linarith
    · nlinarith [sq_nonneg (x + 3/2)]
  · exfalso
    have hx : x ≠ 0 := by
      rintro rfl; nlinarith [sq_nonneg y]
    have hY : (y * (x ^ 3 + 216) / (27 * x ^ 3)) ^ 2 = ((x ^ 3 - 108) / (9 * x ^ 2)) ^ 3 + 1 := by
      rw [div_pow, mul_pow, h]; field_simp; ring
    rcases C36D.rat_points _ _ hY with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [div_eq_iff (by positivity)] at h1
      have : (x - 3) * (x + 6) ^ 2 = 0 := by linear_combination h1
      rcases mul_eq_zero.1 this with h2 | h2
      · apply hy; have : x = 3 := by linarith
        subst this; nlinarith [sq_nonneg y]
      · have : x = -6 := by nlinarith [pow_eq_zero_iff (n := 2) (a := x + 6) two_ne_zero |>.1 h2]
        subst this; nlinarith [sq_nonneg y]
    · rw [div_eq_iff (by positivity)] at h1
      exact no108 x (by linear_combination h1)
    · rw [div_eq_iff (by positivity)] at h1
      exact no18 x (by linear_combination h1)

def E : WeierstrassCurve.Affine ℚ := (⟨0, 0, 0, 0, -27⟩ : WeierstrassCurve ℚ).toAffine

def S : Finset (Option (ℚ × ℚ)) := {none, some (3, 0)}

def g : E.Point → {o : Option (ℚ × ℚ) // o ∈ S}
  | .zero => ⟨none, by simp [S]⟩
  | @Point.some _ _ _ x y h => ⟨some (x, y), by
      have he := (WeierstrassCurve.Affine.equation_iff _ _).1 h.1
      simp [E] at he
      obtain ⟨rfl, rfl⟩ := rat_points x y (by linear_combination he)
      simp [S]⟩

theorem g_inj : Function.Injective g := by
  intro P Q hPQ
  rcases P with _ | ⟨x, y, h⟩ <;> rcases Q with _ | ⟨x', y', h'⟩
  · rfl
  · exact absurd (congrArg Subtype.val hPQ) (by simp [g])
  · exact absurd (congrArg Subtype.val hPQ) (by simp [g])
  · simp only [g, Subtype.mk.injEq, Option.some.injEq, Prod.mk.injEq] at hPQ
    obtain ⟨rfl, rfl⟩ := hPQ
    rfl

instance : Finite E.Point := Finite.of_injective g g_inj

theorem rank_zero : Module.finrank ℤ E.Point = 0 := by
  apply Module.finrank_eq_zero_of_rank_eq_zero
  rw [rank_eq_zero_iff]
  intro P
  refine ⟨(addOrderOf P : ℤ), ?_, ?_⟩
  · exact_mod_cast (addOrderOf_pos P).ne'
  · rw [natCast_zsmul]; exact addOrderOf_nsmul_eq_zero P
end C27R

/- kbk process round 4: transplant E32's local pieces to 36a1 (y^2 = x^3 + 1) against the cached close. -/
open IsDedekindDomain IsDiscreteValuationRing

def C36Q : WeierstrassCurve ℚ := ⟨0, 0, 0, 0, 1⟩

theorem C36Q_Δ : C36Q.Δ = -432 := by
  simp [C36Q, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]; norm_num

instance C36_isIntegral (w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :
    WeierstrassCurve.IsIntegral (w.adicCompletionIntegers ℚ) (C36Q.baseChange (w.adicCompletion ℚ)) :=
  ⟨⟨⟨0, 0, 0, 0, 1⟩, by
    ext <;> simp [C36Q, WeierstrassCurve.baseChange, WeierstrassCurve.map]⟩⟩

theorem C36_good_away_from_6 (w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (h432 : ((432 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal) :
    ((C36Q.baseChange (w.adicCompletion ℚ)).minimal (w.adicCompletionIntegers ℚ)).HasGoodReduction
      (w.adicCompletionIntegers ℚ) := by
  have hm432 : ((-432 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal := by
    intro h; apply h432; have := w.asIdeal.neg_mem h; push_cast at this ⊢; simpa using this
  have hΔ : HeightOneSpectrum.valuation (w.adicCompletion ℚ)
      (maximalIdeal (w.adicCompletionIntegers ℚ)) (C36Q.baseChange (w.adicCompletion ℚ)).Δ = 1 := by
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, C36Q_Δ]
    have := dvr_val_unit w hm432
    simpa using this
  have hm := WeierstrassCurve.valuation_Δ_minimal_eq_one _ _ hΔ
  exact WeierstrassCurve.hasGoodReduction_of_valuation_Δ_eq_one _ _ hm


/- /solve run 7 step 2 (/thinkbigger): the reduction count at every prime p >= 5 is the ZMod p count + 1. -/
open WeierstrassCurve IsDedekindDomain in
theorem C36_red_count_ge5 (p : ℕ) [hpF : Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    let w := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hpF.out⟩
    Nat.card (((C36Q.baseChange (w.adicCompletion ℚ)).minimal (w.adicCompletionIntegers ℚ)).reduction
        (w.adicCompletionIntegers ℚ)).toAffine.Point =
      (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + 1).card + 1 := by
  intro w
  have hpv : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) = p :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hnot : ∀ q : ℕ, q.Prime → q ≠ p → ((q : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal := by
    intro q hq hqp hd
    rw [int_mem_place_iff, hpv] at hd
    exact hqp ((Nat.prime_dvd_prime_iff_eq hpF.out hq).1 (by exact_mod_cast hd)).symm
  have hodd := hnot 2 Nat.prime_two (Ne.symm hp2)
  have h3n := hnot 3 Nat.prime_three (Ne.symm hp3)
  have h432 : ((432 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal := by
    intro h
    have h' : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 4 * ((3 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 3
        ∈ w.asIdeal := by push_cast at h ⊢; norm_num at h ⊢; exact h
    rcases w.isPrime.mem_or_mem h' with h2' | h3'
    · exact hodd (w.isPrime.mem_of_pow_mem 4 h2')
    · exact h3n (w.isPrime.mem_of_pow_mem 3 h3')
  have hgood := C36_good_away_from_6 w h432
  have hm432 : ((-432 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal := by
    intro h; apply h432; have := w.asIdeal.neg_mem h; push_cast at this ⊢; simpa using this
  let R := w.adicCompletionIntegers ℚ
  let K := w.adicCompletion ℚ
  let W' : WeierstrassCurve R := ⟨0, 0, 0, 0, 1⟩
  have hEq : W'.baseChange K = C36Q.baseChange K := by
    ext <;> simp [W', C36Q, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hcardR : Nat.card (IsLocalRing.ResidueField R) = p := by
    rw [card_residueField_adicCompletionIntegers_rat, hpv]
  haveI : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (by rw [hcardR]; exact hpF.out.ne_zero)
  letI : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
  classical
  have hK : Fintype.card (IsLocalRing.ResidueField R) = p := by rw [← Nat.card_eq_fintype_card, hcardR]
  let iso := ringEquivZModOfCard hK
  let E : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, 0, 1⟩
  have hmapE : (W'.map (IsLocalRing.residue R)).map (iso : IsLocalRing.ResidueField R →+* ZMod p) = E := by
    ext <;> simp [W', E, WeierstrassCurve.map]
  have h64p : (-432 : ZMod p) ≠ 0 := by
    intro h
    have h0 : ((2 ^ 4 * 3 ^ 3 : ℕ) : ZMod p) = 0 := by
      have : (432 : ZMod p) = 0 := by simpa using congrArg Neg.neg h
      push_cast; norm_num; exact this
    rw [ZMod.natCast_eq_zero_iff] at h0
    rcases (Nat.Prime.dvd_mul hpF.out).1 h0 with d | d
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hpF.out Nat.prime_two).1 (hpF.out.dvd_of_dvd_pow d))
    · exact hp3 ((Nat.prime_dvd_prime_iff_eq hpF.out Nat.prime_three).1 (hpF.out.dvd_of_dvd_pow d))
  have hEΔ : E.Δ = -432 := by simp [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]; norm_num
  haveI hEell : E.IsElliptic := (E.isElliptic_iff).2 (by rw [hEΔ]; exact Ne.isUnit h64p)
  haveI hW'ell : (W'.map (IsLocalRing.residue R)).IsElliptic := by
    refine ((W'.map (IsLocalRing.residue R)).isElliptic_iff).2 (Ne.isUnit ?_)
    intro h0
    have := congrArg (iso : IsLocalRing.ResidueField R →+* ZMod p) h0
    rw [map_zero, ← WeierstrassCurve.map_Δ, hmapE, hEΔ] at this
    exact h64p this
  haveI hmapell : ((W'.map (IsLocalRing.residue R)).map (iso : IsLocalRing.ResidueField R →+* ZMod p)).IsElliptic := by
    rw [hmapE]; exact hEell
  haveI : (((C36Q.baseChange K).minimal R).reduction R).IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction R).1 hgood
  haveI : IsIntegral R (W'.baseChange K) := by rw [hEq]; infer_instance
  haveI : (((W'.baseChange K).minimal R).reduction R).IsElliptic := by
    have := hgood; rw [← hEq] at this; exact (hasGoodReduction_iff_isElliptic_reduction R).1 this
  have hW : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (W'.baseChange K).Δ = 1 := by
    rw [hEq]
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, C36Q_Δ]
    simpa using dvr_val_unit w hm432
  have hv2 : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (2 : K) = 1 := by
    simpa using dvr_val_unit w hodd
  have hv3 : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (3 : K) = 1 := by
    simpa using dvr_val_unit w h3n
  have J := card_point_minimal_reduction R W' hW hv2 hv3
  have T := card_point_eq_zmod hK (W'.map (IsLocalRing.residue R))
  have L : Nat.card (((C36Q.baseChange K).minimal R).reduction R).toAffine.Point =
      Nat.card (((W'.baseChange K).minimal R).reduction R).toAffine.Point := by rw [hEq]
  have M : Nat.card ((W'.map (IsLocalRing.residue R)).map
      (iso : IsLocalRing.ResidueField R →+* ZMod p)).toAffine.Point = Nat.card E.toAffine.Point := by
    rw [hmapE]
  refine L.trans ((J.trans T).trans (M.trans ?_))
  rw [card_point_eq_equation_succ E, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 2
  apply Finset.filter_congr
  intro xy _
  simp [E, WeierstrassCurve.Affine.equation_iff]
  try (constructor <;> intro h <;> linear_combination h)

open Finset

def c36 (n : ℕ) : ℤ :=
  ((Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter (fun ab =>
      ab.1 ^ 2 + 3 * ab.2 ^ 2 = (n : ℤ) ∧ ab.1 % 3 = 1 ∧ (ab.1 + ab.2) % 2 = 1)).sum (fun ab => ab.1)

theorem c36_inert (p : ℕ) (h3 : p % 3 = 2) : c36 p = 0 := by
  unfold c36
  apply Finset.sum_eq_zero
  intro ab hab
  rw [Finset.mem_filter] at hab
  obtain ⟨_, h1, h2, _⟩ := hab
  exfalso
  have e : (ab.1 ^ 2 + 3 * ab.2 ^ 2) % 3 = 1 := by
    simp [pow_two, Int.add_emod, Int.mul_emod, h2]
  rw [h1] at e
  omega

theorem cbrt_inert (p : ℕ) [hp : Fact p.Prime] (h3 : p % 3 = 2) (x : ZMod p) :
    (x ^ 3) ^ (2 * (p / 3) + 1) = x := by
  have hp' : 2 * p - 1 = 3 * (2 * (p / 3) + 1) := by omega
  rw [← pow_mul, ← hp']
  have h1 : x ^ p = x := ZMod.pow_card x
  have h2 : 2 * p - 1 = p + (p - 1) := by have := hp.out.two_le; omega
  rw [h2, pow_add, h1]
  have h3' : x * x ^ (p - 1) = x ^ p := by
    rw [← pow_succ']; congr 1; have := hp.out.two_le; omega
  rw [h3', h1]

theorem card_inert (p : ℕ) [hp : Fact p.Prime] (h3 : p % 3 = 2) :
    (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + 1).card = p := by
  set e := 2 * (p / 3) + 1
  have hinj : Function.Injective (fun x : ZMod p => x ^ 3) := by
    intro a b h
    have := congrArg (fun z => z ^ e) h
    simp only at this
    rwa [cbrt_inert p h3, cbrt_inert p h3] at this
  have hsurj := Finite.injective_iff_surjective.mp hinj
  have hcb : ∀ z : ZMod p, (z ^ e) ^ 3 = z := by
    intro z
    obtain ⟨w, rfl⟩ := hsurj z
    simp only
    rw [cbrt_inert p h3]
  have hset : (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + 1)
      = univ.image (fun y : ZMod p => ((y ^ 2 - 1) ^ e, y)) := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq]
    constructor
    · intro h
      refine ⟨y, ?_, rfl⟩
      rw [show y ^ 2 - 1 = x ^ 3 by rw [h]; ring, cbrt_inert p h3]
    · rintro ⟨y', h1, rfl⟩
      rw [← h1, hcb]; ring
  rw [hset, card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2), card_univ, ZMod.card]

theorem c36_prime_inert (p : ℕ) [Fact p.Prime] (h3 : p % 3 = 2) :
    c36 p = (p : ℤ) - ((Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + 1).card : ℤ) := by
  rw [c36_inert p h3, card_inert p h3]; ring


theorem c36_exists_gen (p : ℕ) [hp : Fact p.Prime] : ∃ γ : ZMod p, γ ^ (p - 1) = 1 ∧
    (∀ i j, i < p - 1 → j < p - 1 → γ ^ i = γ ^ j → i = j) ∧
    ∀ f : ZMod p → ℤ, ∑ s, f s = f 0 + ∑ k ∈ range (p - 1), f (γ ^ k) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  refine ⟨(g : ZMod p), ?_, ?_, ?_⟩
  · rw [← Units.val_pow_eq_pow_val, ← hord, pow_orderOf_eq_one]; rfl
  · intro i j hi hj h
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val] at h
    have := pow_injOn_Iio_orderOf (x := g) (by rw [hord]; exact hi) (by rw [hord]; exact hj)
      (Units.ext h)
    exact this
  · intro f
    rw [← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod p))]
    congr 1
    symm
    apply Finset.sum_nbij (fun k => (g : ZMod p) ^ k)
    · intro k _
      simp only [mem_erase, mem_univ, and_true]
      exact pow_ne_zero _ (Units.ne_zero g)
    · intro i hi j hj h
      simp only [coe_range, Set.mem_Iio] at hi hj
      simp only at h
      rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val] at h
      exact pow_injOn_Iio_orderOf (x := g) (by rw [hord]; exact hi) (by rw [hord]; exact hj)
        (Units.ext h)
    · intro s hs
      simp only [coe_erase, coe_univ, Set.mem_diff, Set.mem_univ, Set.mem_singleton_iff,
        true_and] at hs
      have hmem : Units.mk0 s hs ∈ Finset.image (fun i => g ^ i) (range (orderOf g)) := by
        rw [IsCyclic.image_range_orderOf hg]; exact mem_univ _
      obtain ⟨k, hk, hk'⟩ := Finset.mem_image.mp hmem
      refine ⟨k, by rw [← hord]; simpa using hk, ?_⟩
      simp only
      rw [← Units.val_pow_eq_pow_val, hk']; rfl
    · intro k _; rfl

theorem c36_shift3 (F : ℕ → ℤ) (hF : ∀ k, F (k + 3) = F k) : ∀ m x, F (3 * m + x) = F x := by
  intro m
  induction m with
  | zero => intro x; simp
  | succ n ih => intro x; rw [show 3 * (n + 1) + x = (3 * n + x) + 3 by ring, hF, ih]

theorem c36_sum_period3 (F : ℕ → ℤ) (hF : ∀ k, F (k + 3) = F k) (m : ℕ) :
    ∑ k ∈ range (3 * m), F k = m * (F 0 + F 1 + F 2) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [show 3 * (n + 1) = 3 * n + 3 by ring, Finset.sum_range_add, ih]
    simp [Finset.sum_range_succ, c36_shift3 F hF]
    push_cast; ring

theorem c36_sum_periodm (F : ℕ → ℤ) (m : ℕ) (hF : ∀ k, F (k + m) = F k) :
    ∑ k ∈ range (3 * m), F k = 3 * ∑ k ∈ range m, F k := by
  rw [show 3 * m = m + m + m by ring, Finset.sum_range_add, Finset.sum_range_add]
  have h1 : ∀ x, F (m + x) = F x := fun x => by rw [add_comm]; exact hF x
  have h2 : ∀ x, F (m + m + x) = F x := fun x => by
    rw [show m + m + x = (x + m) + m by ring, hF, hF]
  simp only [h1, h2]; ring

noncomputable def T36 (p : ℕ) [Fact p.Prime] (t : ZMod p) : ℤ :=
  ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + t)

theorem T36_twist3 (p : ℕ) [Fact p.Prime] (t u : ZMod p) (hu : u ≠ 0) :
    T36 p (u ^ 3 * t) = quadraticChar (ZMod p) u * T36 p t := by
  unfold T36
  have hre : ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + u ^ 3 * t)
      = ∑ y : ZMod p, quadraticChar (ZMod p) ((u * y) ^ 3 + u ^ 3 * t) :=
    (Fintype.sum_equiv (Equiv.mulLeft₀ u hu) _ _ (fun y => rfl)).symm
  rw [hre, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  have e : (u * y) ^ 3 + u ^ 3 * t = u ^ 2 * (u * (y ^ 3 + t)) := by ring
  rw [e, map_mul, map_mul, map_pow, quadraticChar_sq_one hu, one_mul]

theorem T36_twist6 (p : ℕ) [Fact p.Prime] (t u : ZMod p) (hu : u ≠ 0) :
    T36 p (u ^ 6 * t) = T36 p t := by
  have := T36_twist3 p t (u ^ 2) (pow_ne_zero 2 hu)
  rw [← pow_mul] at this
  rw [this, map_pow, quadraticChar_sq_one hu, one_mul]

theorem T36_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : T36 p 0 = 0 := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  unfold T36
  have : ∀ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + 0) = quadraticChar (ZMod p) x := by
    intro x
    rw [add_zero, map_pow]
    by_cases hx : x = 0
    · simp [hx]
    · rcases quadraticChar_dichotomy hx with h | h <;> rw [h] <;> norm_num
  rw [Finset.sum_congr rfl (fun x _ => this x), quadraticChar_sum_zero hch]

theorem T36_sum (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : ∑ t : ZMod p, T36 p t = 0 := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  unfold T36
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro x _
  rw [← quadraticChar_sum_zero hch]
  exact Fintype.sum_equiv (Equiv.addLeft (x ^ 3)) _ _ (fun t => rfl)

theorem T36_chi_sum (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ∑ t : ZMod p, quadraticChar (ZMod p) t * T36 p t = 0 := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  unfold T36
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have h : ∀ x : ZMod p, ∑ t : ZMod p, quadraticChar (ZMod p) t * quadraticChar (ZMod p) (x ^ 3 + t)
      = (if x = 0 then (p : ℤ) else 0) - 1 := by
    intro x
    by_cases hx : x = 0
    · subst hx
      have hterm : ∀ t : ZMod p, quadraticChar (ZMod p) t * quadraticChar (ZMod p) ((0 : ZMod p) ^ 3 + t)
          = 1 - if t = 0 then 1 else 0 := by
        intro t
        by_cases ht : t = 0
        · simp [ht]
        · rw [← map_mul, show t * ((0 : ZMod p) ^ 3 + t) = t ^ 2 by ring, quadraticChar_sq_one' ht]
          simp [ht]
      rw [Finset.sum_congr rfl (fun t _ => hterm t), Finset.sum_sub_distrib]
      simp [ZMod.card]
    · have hc : -x ^ 3 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 3 hx)
      rw [if_neg hx, zero_sub, ← sum_quadraticChar_mul_shift hch hc]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [← map_mul]; congr 1; ring
  rw [Finset.sum_congr rfl (fun x _ => h x), Finset.sum_sub_distrib]
  simp [ZMod.card]

theorem T36_chi_sq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ∑ t : ZMod p, quadraticChar (ZMod p) t * T36 p t ^ 2 = 0 := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  obtain ⟨r, hr⟩ := quadraticChar_exists_neg_one hch
  have hr0 : r ≠ 0 := by intro h; rw [h, quadraticChar_zero] at hr; norm_num at hr
  have hS : ∑ t : ZMod p, quadraticChar (ZMod p) t * T36 p t ^ 2
      = ∑ t : ZMod p, quadraticChar (ZMod p) (r ^ 3 * t) * T36 p (r ^ 3 * t) ^ 2 :=
    (Fintype.sum_equiv (Equiv.mulLeft₀ (r ^ 3) (pow_ne_zero 3 hr0)) _ _ (fun t => rfl)).symm
  have hT : ∀ t : ZMod p, quadraticChar (ZMod p) (r ^ 3 * t) * T36 p (r ^ 3 * t) ^ 2
      = -(quadraticChar (ZMod p) t * T36 p t ^ 2) := by
    intro t
    rw [T36_twist3 p t r hr0, map_mul, map_pow, hr]; ring
  rw [Finset.sum_congr rfl (fun t _ => hT t), Finset.sum_neg_distrib] at hS
  linarith

theorem cube_roots (p : ℕ) [Fact p.Prime] {ω : ZMod p} (hω3 : ω ^ 3 = 1) (hω1 : ω ≠ 1)
    {x : ZMod p} (hx : x ≠ 0) :
    (univ.filter (fun y : ZMod p => x ^ 3 = y ^ 3)) = {x, ω * x, ω ^ 2 * x} ∧
    (univ.filter (fun y : ZMod p => x ^ 3 = y ^ 3)).card = 3 := by
  have hsum : ω ^ 2 + ω + 1 = 0 := by
    have : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hω3
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) hω1
    · exact h
  have hω0 : ω ≠ 0 := by rintro rfl; norm_num at hω3
  have hset : (univ.filter (fun y : ZMod p => x ^ 3 = y ^ 3)) = {x, ω * x, ω ^ 2 * x} := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · intro h
      have : (y - x) * (y - ω * x) * (y - ω ^ 2 * x) = 0 := by
        linear_combination (-1 : ZMod p) * h + (x ^ 2 * y - x * y ^ 2) * hsum + (x ^ 2 * y - x ^ 3) * hω3
      rcases mul_eq_zero.mp this with h1 | h1
      · rcases mul_eq_zero.mp h1 with h2 | h2
        · exact Or.inl (sub_eq_zero.mp h2)
        · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
      · exact Or.inr (Or.inr (sub_eq_zero.mp h1))
    · rintro (rfl | rfl | rfl)
      · rfl
      · rw [mul_pow, hω3, one_mul]
      · rw [mul_pow, ← pow_mul, show 2 * 3 = 3 * 2 by rfl, pow_mul, hω3, one_pow, one_mul]
  refine ⟨hset, ?_⟩
  rw [hset]
  have h12 : ω ^ 2 ≠ 1 := by
    intro h
    apply hω1
    have : ω = ω ^ 3 := by rw [show ω ^ 3 = ω ^ 2 * ω by ring, h, one_mul]
    rw [this, hω3]
  have hω2 : ω ≠ ω ^ 2 := by
    intro h; apply hω1
    have : ω * (ω - 1) = 0 := by linear_combination -h
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' hω0
    · exact sub_eq_zero.mp h'
  rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
  · simp only [mem_singleton]
    intro h; exact hω2 (mul_right_cancel₀ hx h)
  · simp only [mem_insert, mem_singleton, not_or]
    constructor
    · intro h; exact hω1 (mul_right_cancel₀ hx (by rw [one_mul]; exact h.symm))
    · intro h; exact h12 (mul_right_cancel₀ hx (by rw [one_mul]; exact h.symm))

theorem T36_moment (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) {ω : ZMod p} (hω3 : ω ^ 3 = 1)
    (hω1 : ω ≠ 1) : ∑ t : ZMod p, T36 p t ^ 2 = 2 * p * (p - 1) := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  set χ := quadraticChar (ZMod p) with hχ
  have step1 : ∀ t : ZMod p, T36 p t ^ 2
      = ∑ x : ZMod p, ∑ y : ZMod p, χ ((x ^ 3 + t) * (y ^ 3 + t)) := by
    intro t
    unfold T36
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
    rw [← map_mul]
  have inner : ∀ x y : ZMod p, ∑ t : ZMod p, χ ((x ^ 3 + t) * (y ^ 3 + t))
      = if x ^ 3 = y ^ 3 then (p : ℤ) - 1 else -1 := by
    intro x y
    split_ifs with h
    · rw [h]
      have hterm : ∀ t : ZMod p, χ ((y ^ 3 + t) * (y ^ 3 + t)) = 1 - if t = -y ^ 3 then 1 else 0 := by
        intro t
        by_cases ht : t = -y ^ 3
        · rw [if_pos ht, ht]; simp [hχ]
        · have hne : y ^ 3 + t ≠ 0 := by
            intro h'; apply ht; linear_combination h'
          rw [← sq, quadraticChar_sq_one' hne]; simp [ht]
      rw [Finset.sum_congr rfl (fun t _ => hterm t), Finset.sum_sub_distrib]
      simp [ZMod.card]
    · have hab : -x ^ 3 ≠ -y ^ 3 := by intro h'; apply h; linear_combination -h'
      rw [← sum_quadraticChar_two_roots hch hab]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      congr 1; ring
  have hrow : ∀ x : ZMod p, ∑ y : ZMod p, (if x ^ 3 = y ^ 3 then (p : ℤ) - 1 else -1)
      = if x = 0 then 0 else 2 * (p : ℤ) := by
    intro x
    have e1 : ∑ y : ZMod p, (if x ^ 3 = y ^ 3 then (p : ℤ) - 1 else -1)
        = ((univ.filter fun y : ZMod p => x ^ 3 = y ^ 3).card : ℤ) * p - p := by
      rw [show (∑ y : ZMod p, if x ^ 3 = y ^ 3 then (p : ℤ) - 1 else -1)
          = ∑ y : ZMod p, ((if x ^ 3 = y ^ 3 then (p : ℤ) else 0) - 1) from
          Finset.sum_congr rfl (fun y _ => by split_ifs <;> ring)]
      rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      simp [ZMod.card]
    rw [e1]
    by_cases hx : x = 0
    · subst hx
      have : (univ.filter fun y : ZMod p => (0 : ZMod p) ^ 3 = y ^ 3) = {0} := by
        ext y
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · intro h
          exact (pow_eq_zero_iff (n := 3) (by norm_num)).mp (by rw [← h]; ring)
        · rintro rfl; rfl
      rw [if_pos rfl, this]; simp
    · rw [if_neg hx, (cube_roots p hω3 hω1 hx).2]; push_cast; ring
  rw [Finset.sum_congr rfl (fun t _ => step1 t), Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun x _ => Finset.sum_comm)]
  rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => inner x y))]
  rw [Finset.sum_congr rfl (fun x _ => hrow x)]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
  have hc : (Finset.univ.filter (fun x : ZMod p => ¬ x = 0)).card = p - 1 := by
    rw [Finset.filter_ne' Finset.univ 0, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card]
  rw [hc]
  have hp1 : 1 ≤ p := hp.out.one_le
  push_cast [Nat.cast_sub hp1]
  ring

theorem U36_sum (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : ∑ s : ZMod p, T36 p (s ^ 2) = 0 := by
  rw [sum_sq_fiber p hp2 (T36 p)]
  simp only [add_mul, one_mul, Finset.sum_add_distrib, T36_chi_sum p hp2, T36_sum p hp2, add_zero]

theorem U36_sq_sum (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {ω : ZMod p} (hω3 : ω ^ 3 = 1)
    (hω1 : ω ≠ 1) : ∑ s : ZMod p, T36 p (s ^ 2) ^ 2 = 2 * p * (p - 1) := by
  rw [sum_sq_fiber p hp2 (fun t => T36 p t ^ 2)]
  simp only [add_mul, one_mul, Finset.sum_add_distrib, T36_chi_sq p hp2, T36_moment p hp2 hω3 hω1,
    zero_add]

theorem card_affine_36 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ((univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + 1)).card : ℤ)
      = p + T36 p 1 := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have hfib : ∀ x : ZMod p, ((univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 + 1)).card : ℤ)
      = quadraticChar (ZMod p) (x ^ 3 + 1) + 1 := by
    intro x
    have h := quadraticChar_card_sqrts hch (x ^ 3 + 1)
    rw [← h]; congr 2; ext y; simp
  have hsplit : ((univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + 1)).card : ℤ)
      = ∑ x : ZMod p, ((univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 + 1)).card : ℤ) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.card_filter]; push_cast; rfl
  rw [hsplit, Finset.sum_congr rfl (fun x _ => hfib x), Finset.sum_add_distrib]
  unfold T36
  simp [ZMod.card]; ring

theorem T36_one_even (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) {ω : ZMod p} (hω3 : ω ^ 3 = 1)
    (hω1 : ω ≠ 1) : T36 p 1 % 2 = 0 := by
  set χ := quadraticChar (ZMod p)
  have hterm : ∀ x : ZMod p, Even (χ (x ^ 3 + 1) + (if x ^ 3 + 1 = 0 then 1 else 0) - 1) := by
    intro x
    by_cases hz : x ^ 3 + 1 = 0
    · rw [hz, if_pos rfl]; simp [χ]
    · rw [if_neg hz]
      rcases quadraticChar_dichotomy hz with h | h <;> rw [h] <;> decide
  have hE : Even (∑ x : ZMod p, (χ (x ^ 3 + 1) + (if x ^ 3 + 1 = 0 then 1 else 0) - 1)) :=
    Finset.even_sum _ (fun x _ => hterm x)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_filter] at hE
  have hcnt : (univ.filter (fun x : ZMod p => x ^ 3 + 1 = 0)) = univ.filter (fun y : ZMod p => (-1 : ZMod p) ^ 3 = y ^ 3) := by
    apply Finset.filter_congr
    intro x _
    constructor
    · intro h; linear_combination -h
    · intro h; linear_combination -h
  rw [hcnt] at hE
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, ZMod.card] at hE
  rw [(cube_roots p hω3 hω1 (neg_ne_zero.mpr one_ne_zero)).2] at hE
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.out.odd_of_ne_two hp2)
  have hT : T36 p 1 = ∑ x : ZMod p, χ (x ^ 3 + 1) := rfl
  rw [hT]
  rw [Int.even_iff] at hE
  push_cast at hE
  generalize ∑ x : ZMod p, χ (x ^ 3 + 1) = S at hE ⊢
  omega

theorem rep_aux (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) {a b c d : ℤ} (h1 : a ^ 2 + 3 * b ^ 2 = p)
    (h2 : c ^ 2 + 3 * d ^ 2 = p) (hd : (p : ℤ) ∣ a * c + 3 * b * d) : a ^ 2 = c ^ 2 := by
  obtain ⟨e, he⟩ := hd
  have id2 : (a * c + 3 * b * d) ^ 2 + 3 * (a * d - b * c) ^ 2 = (p : ℤ) ^ 2 := by
    linear_combination (c ^ 2 + 3 * d ^ 2) * h1 + (p : ℤ) * h2
  rw [he] at id2
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  by_cases he0 : e = 0
  · exfalso
    rw [he0] at id2
    have h3 : (3 : ℤ) ∣ (p : ℤ) ^ 2 := ⟨(a * d - b * c) ^ 2, by linarith⟩
    have h3' : (3 : ℤ) ∣ (p : ℤ) := Int.prime_three.dvd_of_dvd_pow h3
    have h3n : 3 ∣ p := by exact_mod_cast h3'
    rcases hp.eq_one_or_self_of_dvd 3 h3n with h | h <;> omega
  · have he1 : 1 ≤ e ^ 2 := by
      have := pow_pos (abs_pos.mpr he0) 2
      rw [sq_abs] at this; omega
    have hz : (a * d - b * c) ^ 2 = 0 := by
      nlinarith [sq_nonneg (a * d - b * c), mul_le_mul_of_nonneg_left he1 (sq_nonneg (p : ℤ))]
    have had : a * d = b * c := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hz; linarith
    have hbd : b ^ 2 * p = d ^ 2 * p := by
      linear_combination (-b ^ 2) * h2 + d ^ 2 * h1 + (-(a * d + b * c)) * had
    have hb : b ^ 2 = d ^ 2 := mul_right_cancel₀ (ne_of_gt hp0) hbd
    linarith

theorem rep_unique (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) {a b c d : ℤ} (h1 : a ^ 2 + 3 * b ^ 2 = p)
    (h2 : c ^ 2 + 3 * d ^ 2 = p) : a ^ 2 = c ^ 2 := by
  have key : (a * c + 3 * b * d) * (a * c + 3 * b * (-d)) = (p : ℤ) * (p - 3 * b ^ 2 - 3 * d ^ 2) := by
    linear_combination c ^ 2 * h1 + ((p : ℤ) - 3 * b ^ 2) * h2
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hpp.dvd_or_dvd ⟨_, key⟩ with h | h
  · exact rep_aux p hp hp5 h1 h2 h
  · exact rep_aux p hp hp5 h1 (by rw [neg_sq]; exact h2) h

theorem c36_split_eval (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) {a b : ℤ} (hab : a ^ 2 + 3 * b ^ 2 = p)
    (ha : a % 3 = 1) : c36 p = 2 * a := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hb0 : b ≠ 0 := by
    rintro rfl
    have : a.natAbs ^ 2 = p := by
      have : ((a.natAbs ^ 2 : ℕ) : ℤ) = p := by push_cast; rw [sq_abs]; linarith
      exact_mod_cast this
    have hdvd : a.natAbs ∣ p := ⟨a.natAbs, by rw [← this]; ring⟩
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h | h
    · rw [h] at this; omega
    · rw [h] at this; nlinarith
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hpar : (a + b) % 2 = 1 := by
    obtain ⟨k1, h1⟩ := Int.even_mul_pred_self a
    obtain ⟨k2, h2⟩ := Int.even_mul_pred_self b
    have : a + b = (p : ℤ) - 2 * b - 2 * k1 - 6 * k2 := by linear_combination hab - h1 - 3 * h2
    omega
  have hbound : ∀ x y : ℤ, x ^ 2 + 3 * y ^ 2 = p → (-(p : ℤ) ≤ x ∧ x ≤ p) ∧ (-(p : ℤ) ≤ y ∧ y ≤ p) := by
    intro x y h
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x - 1), sq_nonneg (x + 1),
      sq_nonneg (y - 1), sq_nonneg (y + 1)]
  have hset : ((Finset.Icc (-(p : ℤ)) p ×ˢ Finset.Icc (-(p : ℤ)) p).filter (fun ab =>
      ab.1 ^ 2 + 3 * ab.2 ^ 2 = (p : ℤ) ∧ ab.1 % 3 = 1 ∧ (ab.1 + ab.2) % 2 = 1)) = {(a, b), (a, -b)} := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨_, hxy, hx3, _⟩
      have hx2 : x ^ 2 = a ^ 2 := rep_unique p hp hp5 hxy hab
      have hy2 : y ^ 2 = b ^ 2 := by linarith
      have hxa : x = a := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx2 with h | h
        · exact h
        · exfalso; rw [h] at hx3; omega
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy2 with h | h
      · exact Or.inl ⟨hxa, h⟩
      · exact Or.inr ⟨hxa, h⟩
    · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
      · rw [hx, hy]; exact ⟨hbound a b hab, hab, ha, hpar⟩
      · rw [hx, hy]
        have hab' : a ^ 2 + 3 * (-b) ^ 2 = p := by rw [neg_sq]; exact hab
        exact ⟨hbound a (-b) hab', hab', ha, by omega⟩
  unfold c36
  rw [hset, Finset.sum_pair]
  · ring
  · intro h
    apply hb0
    have := (Prod.mk.inj h).2
    linarith

theorem T36_one_mod3 (p : ℕ) [Fact p.Prime] (γ : ZMod p) (hγ1 : γ ^ (p - 1) = 1)
    (hsum : ∀ f : ZMod p → ℤ, ∑ s, f s = f 0 + ∑ k ∈ range (p - 1), f (γ ^ k))
    (m : ℕ) (hm : p - 1 = 3 * m) : ∃ X : ℤ, T36 p 1 = 1 + 3 * X := by
  unfold T36
  rw [hsum, hm]
  have hper : ∀ k, quadraticChar (ZMod p) ((γ ^ (k + m)) ^ 3 + 1) = quadraticChar (ZMod p) ((γ ^ k) ^ 3 + 1) := by
    intro k
    have : (γ ^ (k + m)) ^ 3 = (γ ^ k) ^ 3 * γ ^ (3 * m) := by ring
    rw [this, ← hm, hγ1, mul_one]
  rw [c36_sum_periodm (fun k => quadraticChar (ZMod p) ((γ ^ k) ^ 3 + 1)) m hper]
  refine ⟨∑ k ∈ range m, quadraticChar (ZMod p) ((γ ^ k) ^ 3 + 1), ?_⟩
  simp

theorem c36_prime_split (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) (h3 : p % 3 = 1) :
    c36 p = (p : ℤ) - ((Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + 1).card : ℤ) := by
  obtain ⟨γ, hγ1, hinj, hsum⟩ := c36_exists_gen p
  have hp2 : p ≠ 2 := by omega
  set m := (p - 1) / 3 with hmdef
  have hm : p - 1 = 3 * m := by omega
  have hm0 : 0 < m := by omega
  have hγ0 : γ ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hγ1
    exact zero_ne_one hγ1
  have hω3 : (γ ^ m) ^ 3 = 1 := by rw [← pow_mul, mul_comm, ← hm, hγ1]
  have hω1 : γ ^ m ≠ 1 := by
    intro h
    have := hinj m 0 (by omega) (by omega) (by rw [pow_zero]; exact h)
    omega
  set U : ℕ → ℤ := fun k => T36 p ((γ ^ k) ^ 2) with hU
  have hper : ∀ k, U (k + 3) = U k := by
    intro k
    simp only [hU]
    rw [show (γ ^ (k + 3)) ^ 2 = γ ^ 6 * (γ ^ k) ^ 2 by ring, T36_twist6 p _ γ hγ0]
  have hper2 : ∀ k, U (k + 3) ^ 2 = U k ^ 2 := fun k => by rw [hper]
  have e1 := hsum (fun s => T36 p (s ^ 2))
  rw [U36_sum p hp2, hm] at e1
  have e1' := c36_sum_period3 U hper m
  simp only [hU] at e1'
  rw [e1'] at e1
  have e2 := hsum (fun s => T36 p (s ^ 2) ^ 2)
  rw [U36_sq_sum p hp2 hω3 hω1, hm] at e2
  have e2' := c36_sum_period3 (fun k => U k ^ 2) hper2 m
  simp only [hU] at e2'
  rw [e2'] at e2
  have h00 : T36 p ((0 : ZMod p) ^ 2) = 0 := by
    rw [show (0 : ZMod p) ^ 2 = 0 by ring]; exact T36_zero p hp2
  simp only [h00, zero_add, pow_zero, one_pow, pow_one] at e1 e2
  set A := T36 p 1
  set B := T36 p (γ ^ 2)
  set C := T36 p ((γ ^ 2) ^ 2)
  have hpm : (p : ℤ) - 1 = 3 * m := by
    have : ((p - 1 : ℕ) : ℤ) = ((3 * m : ℕ) : ℤ) := by rw [hm]
    push_cast [Nat.cast_sub hp.out.one_le] at this; linarith
  have hmz : (m : ℤ) ≠ 0 := by exact_mod_cast hm0.ne'
  have s1 : A + B + C = 0 := by
    have : (m : ℤ) * (A + B + C) = m * 0 := by linarith
    exact mul_left_cancel₀ hmz this
  have s2 : A ^ 2 + B ^ 2 + C ^ 2 = 6 * p := by
    have : (m : ℤ) * (A ^ 2 + B ^ 2 + C ^ 2) = m * (6 * p) := by rw [hpm] at e2; linarith
    exact mul_left_cancel₀ hmz this
  have hC : C = -A - B := by linarith
  rw [hC] at s2
  have hq : A ^ 2 + A * B + B ^ 2 = 3 * p := by nlinarith
  have hA2 : A % 2 = 0 := T36_one_even p hp2 hω3 hω1
  obtain ⟨X, hX⟩ := T36_one_mod3 p γ hγ1 hsum m hm
  set a := -(A / 2) with ha
  have hAa : A = -2 * a := by omega
  have hkey : (B - a) ^ 2 + 3 * a ^ 2 = 3 * p := by rw [hAa] at hq; linear_combination hq
  have h3d : (3 : ℤ) ∣ (B - a) := Int.prime_three.dvd_of_dvd_pow (n := 2) ⟨(p : ℤ) - a ^ 2, by linear_combination hkey⟩
  obtain ⟨b, hb⟩ := h3d
  have hab : a ^ 2 + 3 * b ^ 2 = p := by
    rw [hb] at hkey
    have : (3 : ℤ) * (a ^ 2 + 3 * b ^ 2) = 3 * p := by linear_combination hkey
    exact mul_left_cancel₀ (by norm_num) this
  have ha3 : a % 3 = 1 := by omega
  rw [c36_split_eval p hp.out hp5 hab ha3, card_affine_36 p hp2]
  linarith

theorem c36_prime (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    c36 p = (p : ℤ) - ((Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + 1).card : ℤ) := by
  have h : p % 3 = 1 ∨ p % 3 = 2 := by
    have : ¬ 3 ∣ p := by
      intro h3
      rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd 3 h3 with h | h <;> omega
    omega
  rcases h with h | h
  · exact c36_prime_split p hp5 h
  · exact c36_prime_inert p h


/- 36a1 prime values: Mathlib's L-function coefficient at every prime p >= 5 equals c36 p.
   = LFunction_apply_prime_of_good + C36_red_count_ge5 (reduction count) + c36_prime (agent). -/
theorem c36_hprime_ge5 (p : ℕ) [hpF : Fact p.Prime] (hp5 : 5 ≤ p) : C36Q.LFunction p = c36 p := by
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hpF.out⟩
  have hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hnot : ∀ q : ℕ, q.Prime → q ≠ p → ((q : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
    intro q hq hqp hd
    rw [int_mem_place_iff, hpv] at hd
    exact hqp ((Nat.prime_dvd_prime_iff_eq hpF.out hq).1 (by exact_mod_cast hd)).symm
  have h2 := hnot 2 Nat.prime_two (Ne.symm hp2)
  have h3 := hnot 3 Nat.prime_three (Ne.symm hp3)
  have h432 : ((432 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
    intro h
    have h' : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 4 * ((3 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 3
        ∈ v.asIdeal := by push_cast at h ⊢; norm_num at h ⊢; exact h
    rcases v.isPrime.mem_or_mem h' with h2' | h3'
    · exact h2 (v.isPrime.mem_of_pow_mem 4 h2')
    · exact h3 (v.isPrime.mem_of_pow_mem 3 h3')
  have h := WeierstrassCurve.LFunction_apply_prime_of_good C36Q v (C36_good_away_from_6 v h432)
  rw [hpv] at h
  have hc := C36_red_count_ge5 p hp2 hp3
  simp only at hc
  rw [h, hc, c36_prime p hp5]
  push_cast
  ring


/- 36a1 wall A: Mathlib's L-function coefficients = c, from multiplicativity + prime values + recursion.
   Good primes (p not 2, 3) via C36_good_away_from_6; bad primes 2, 3 carried as one named hypothesis. -/
theorem C36_LFunction_rec (hbad : ∀ p, p = 2 ∨ p = 3 → ∀ k, 1 ≤ k → C36Q.LFunction (p ^ k) = 0)
    (p : ℕ) (hp : p.Prime) (k : ℕ) :
    C36Q.LFunction (p ^ (k + 2)) =
      C36Q.LFunction p * C36Q.LFunction (p ^ (k + 1)) -
        (if p = 2 ∨ p = 3 then 0 else (p : ℤ)) * C36Q.LFunction (p ^ k) := by
  by_cases hb : p = 2 ∨ p = 3
  · rw [if_pos hb, hbad p hb (k + 2) (by omega), hbad p hb (k + 1) (by omega)]; simp
  · rw [if_neg hb]
    push_neg at hb
    set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm (⟨p, hp⟩ : Nat.Primes)
    have hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have hnot : ∀ q : ℕ, q.Prime → q ≠ p → ((q : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
      intro q hq hqp hd
      rw [int_mem_place_iff, hpv] at hd
      exact hqp ((Nat.prime_dvd_prime_iff_eq hp hq).1 (by exact_mod_cast hd)).symm
    have h2 := hnot 2 Nat.prime_two (Ne.symm hb.1)
    have h3 := hnot 3 Nat.prime_three (Ne.symm hb.2)
    have h432 : ((432 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
      intro h
      have h' : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 4 * ((3 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 3
          ∈ v.asIdeal := by push_cast at h ⊢; norm_num at h ⊢; exact h
      rcases v.isPrime.mem_or_mem h' with h2' | h3'
      · exact h2 (v.isPrime.mem_of_pow_mem 4 h2')
      · exact h3 (v.isPrime.mem_of_pow_mem 3 h3')
    have := WeierstrassCurve.LFunction_rec_of_good C36Q v (C36_good_away_from_6 v h432) k
    simpa only [hpv] using this

theorem C36_wallA (hbad : ∀ p, p = 2 ∨ p = 3 → ∀ k, 1 ≤ k → C36Q.LFunction (p ^ k) = 0)
    (c : ArithmeticFunction ℤ) (hm : c.IsMultiplicative)
    (hprime : ∀ p, p.Prime → C36Q.LFunction p = c p)
    (hrec : ∀ p, p.Prime → ∀ k, c (p ^ (k + 2)) =
      c p * c (p ^ (k + 1)) - (if p = 2 ∨ p = 3 then 0 else (p : ℤ)) * c (p ^ k)) :
    ∀ n, C36Q.LFunction n = c n := by
  have h := eq_of_recursion (WeierstrassCurve.LFunction_isMultiplicative C36Q) hm
    (fun p => if p = 2 ∨ p = 3 then 0 else (p : ℤ)) hprime (fun p hp k => C36_LFunction_rec hbad p hp k) hrec
  intro n; rw [h]

open IsDedekindDomain WithZero IsDiscreteValuationRing


theorem C36Q_c₄ : C36Q.c₄ = 0 := by
  simp [C36Q, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]

theorem pow12_ne_exp_n (x : ℤᵐ⁰) (n : ℤ) (hn : ¬ (12 : ℤ) ∣ n) : x ^ 12 ≠ exp n := by
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using (WithZero.exp_ne_zero (a := n)).symm
  · rw [← WithZero.exp_log hx, ← WithZero.exp_nsmul]
    intro h
    have := WithZero.exp_injective h
    apply hn
    refine ⟨WithZero.log x, ?_⟩
    rw [← this, nsmul_eq_mul]
    push_cast
    ring

section redC
variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

theorem val_Δ_vc_ne_one_gen (W : WeierstrassCurve K) (n : ℤ) (hn : ¬ (12 : ℤ) ∣ n)
    (hW : HeightOneSpectrum.valuation K (maximalIdeal R) W.Δ = exp (-n))
    (C : WeierstrassCurve.VariableChange K) :
    HeightOneSpectrum.valuation K (maximalIdeal R) (C • W).Δ ≠ 1 := by
  rw [WeierstrassCurve.variableChange_Δ, map_mul, map_pow, hW]
  intro h
  apply pow12_ne_exp_n (HeightOneSpectrum.valuation K (maximalIdeal R) (C.u⁻¹ : Kˣ)) n hn
  have h6 : exp (-n) * exp n = (1 : ℤᵐ⁰) := by rw [← WithZero.exp_add]; simp
  calc _ = HeightOneSpectrum.valuation K (maximalIdeal R) (C.u⁻¹ : Kˣ) ^ 12 *
        (exp (-n) * exp n) := by rw [h6, mul_one]
    _ = exp n := by rw [← mul_assoc, h, one_mul]

theorem not_good_minimal_gen (W : WeierstrassCurve K) (n : ℤ) (hn : ¬ (12 : ℤ) ∣ n)
    (hW : HeightOneSpectrum.valuation K (maximalIdeal R) W.Δ = exp (-n)) :
    ¬ (W.minimal R).HasGoodReduction R := by
  intro h
  exact val_Δ_vc_ne_one_gen R W n hn hW _ h.goodReduction

theorem not_mult_c4_zero_vc (W : WeierstrassCurve K) (hc : W.c₄ = 0)
    (C : WeierstrassCurve.VariableChange K)
    (hc' : HeightOneSpectrum.valuation K (maximalIdeal R) (C • W).c₄ = 1) : False := by
  rw [WeierstrassCurve.variableChange_c₄, hc, mul_zero, map_zero] at hc'
  exact zero_ne_one hc'

theorem not_mult_minimal_c4 (W : WeierstrassCurve K) (hc : W.c₄ = 0) :
    ¬ (W.minimal R).HasMultiplicativeReduction R := fun h =>
  not_mult_c4_zero_vc R W hc _ h.multiplicativeReduction
end redC

theorem dvr_val_three (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hv : v.asIdeal = Ideal.span {((3 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)) 3 = exp (-1 : ℤ) := by
  have hm := completion_maximalIdeal_eq v (p := 3) (by norm_num) hv
  have h := HeightOneSpectrum.valuation_of_algebraMap (K := v.adicCompletion ℚ)
    (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ))
    ((3 : ℤ) : v.adicCompletionIntegers ℚ)
  have hne : ((3 : ℤ) : v.adicCompletionIntegers ℚ) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun x : v.adicCompletionIntegers ℚ => Valued.v (x : v.adicCompletion ℚ)) h0
    simp only [ZeroMemClass.coe_zero, map_zero] at h1
    rw [show (((3 : ℤ) : v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ) =
      ((3 : ℤ) : v.adicCompletion ℚ) by push_cast; rfl, completion_val_gen v (by norm_num) hv] at h1
    exact exp_ne_zero h1
  rw [HeightOneSpectrum.intValuation_singleton _ hne (by exact hm)] at h
  convert h using 2
  simp
  norm_cast

theorem C36_Δval_two (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (C36Q.baseChange (v.adicCompletion ℚ)).Δ
          = exp (-(4 : ℤ)) := by
  have h3 : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) 3 = 1 := by
    have := dvr_val_unit v (s := 3) (by rw [hv, Ideal.mem_span_singleton]; rintro ⟨c, hc⟩; have := congrArg Rat.ringOfIntegersEquiv hc; simp only [map_mul, map_ofNat, map_intCast, Int.cast_ofNat] at this; omega)
    simpa using this
  have h2 := dvr_val_two v hv
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, C36Q_Δ, map_neg, map_ofNat]
  rw [show (432 : v.adicCompletion ℚ) = 2 ^ 4 * 3 ^ 3 by norm_num, Valuation.map_neg, map_mul,
    map_pow, map_pow, h2, h3, one_pow, mul_one, ← WithZero.exp_nsmul]
  norm_num

theorem C36_Δval_three (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hv : v.asIdeal = Ideal.span {((3 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (C36Q.baseChange (v.adicCompletion ℚ)).Δ
          = exp (-(3 : ℤ)) := by
  have h2 : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) 2 = 1 := by
    have := dvr_val_unit v (s := 2) (by rw [hv, Ideal.mem_span_singleton]; rintro ⟨c, hc⟩; have := congrArg Rat.ringOfIntegersEquiv hc; simp only [map_mul, map_ofNat, map_intCast, Int.cast_ofNat] at this; omega)
    simpa using this
  have h3 := dvr_val_three v hv
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, C36Q_Δ, map_neg, map_ofNat]
  rw [show (432 : v.adicCompletion ℚ) = 2 ^ 4 * 3 ^ 3 by norm_num, Valuation.map_neg, map_mul,
    map_pow, map_pow, h2, h3, one_pow, one_mul, ← WithZero.exp_nsmul]
  norm_num

theorem C36_c4_bc (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :
    (C36Q.baseChange (v.adicCompletion ℚ)).c₄ = 0 := by
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, C36Q_c₄, map_zero]

theorem C36_local_of_val (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) (n : ℤ)
    (hn : ¬ (12 : ℤ) ∣ n)
    (hΔ : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (C36Q.baseChange (v.adicCompletion ℚ)).Δ
          = exp (-n)) (k : ℕ) (hk : 1 ≤ k) :
    (C36Q.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ)
      (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ^ k) = 0 := by
  have hm := not_mult_minimal_c4 (v.adicCompletionIntegers ℚ) _ (C36_c4_bc v)
  refine WeierstrassCurve.localEulerFactor_ppow_of_additive _ _
    (not_good_minimal_gen _ _ n hn hΔ) hm (fun h => hm h.toHasMultiplicativeReduction) ?_ k hk
  rw [card_residueField_adicCompletionIntegers_rat]
  exact (Rat.HeightOneSpectrum.primesEquiv v).2.one_lt

theorem C36_LFunction_ppow_of_local (p : ℕ) (hp : p.Prime)
    (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p)
    (hloc : ∀ k, 1 ≤ k → (C36Q.baseChange (v.adicCompletion ℚ)).localEulerFactor
      (v.adicCompletionIntegers ℚ)
      (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ^ k) = 0)
    (k : ℕ) (hk : 1 ≤ k) : C36Q.LFunction (p ^ k) = 0 := by
  have hcard := fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) =>
    card_residueField_adicCompletionIntegers_rat w
  have hq : ∀ w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      1 < Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ)) := fun w => by
    rw [hcard w]; exact (Rat.HeightOneSpectrum.primesEquiv w).2.one_lt
  unfold WeierstrassCurve.LFunction
  rw [eulerProduct_apply_ppow_single _ ?hf ?h1 hp v ?ht k]
  · have := hloc k hk
    rwa [hcard v, hpv] at this
  · intro n
    refine WeierstrassCurve.cofinite_trivial_of_card_tendsto
      (fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => (w.adicCompletionIntegers ℚ))
      (fun w => w.adicCompletion ℚ) (fun w => C36Q.baseChange (w.adicCompletion ℚ)) hq ?_ n
    intro m
    have hfin : {q : Nat.Primes | (q : ℕ) ≤ m}.Finite :=
      ((Set.finite_Iic m).preimage (Subtype.val_injective.injOn))
    refine (hfin.preimage (Rat.HeightOneSpectrum.primesEquiv.injective.injOn)).subset ?_
    intro w hw
    simpa [hcard w] using hw
  · intro w
    exact WeierstrassCurve.localEulerFactor_apply_one _ _
  · intro w hw j hj
    apply WeierstrassCurve.localEulerFactor_apply_of_not_pow _ _ (hq w)
    rintro ⟨i, hi⟩
    rw [hcard w] at hi
    have hwp := (Rat.HeightOneSpectrum.primesEquiv w).2
    have hi0 : i ≠ 0 := by
      rintro rfl
      simp at hi
      have := Nat.one_lt_pow (Nat.one_le_iff_ne_zero.mp hj) hp.one_lt
      omega
    have hdvd : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) ∣ p ^ j := hi ▸ dvd_pow_self _ hi0
    have h2 := (Nat.prime_dvd_prime_iff_eq hwp hp).1 (hwp.dvd_of_dvd_pow hdvd)
    exact hw (Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext (h2.trans hpv.symm)))

theorem C36_LFunction_bad (p : ℕ) (hp : p = 2 ∨ p = 3) (k : ℕ) (hk : 1 ≤ k) :
    C36Q.LFunction (p ^ k) = 0 := by
  rcases hp with rfl | rfl
  · set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm
      (⟨2, Nat.prime_two⟩ : Nat.Primes)
    have hp2 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 2 :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)} := by
      rw [place_asIdeal_eq, hp2]; rfl
    exact C36_LFunction_ppow_of_local 2 Nat.prime_two v hp2
      (fun j hj => C36_local_of_val v 4 (by decide) (C36_Δval_two v hv) j hj) k hk
  · set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm
      (⟨3, Nat.prime_three⟩ : Nat.Primes)
    have hp3 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 3 :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have hv : v.asIdeal = Ideal.span {((3 : ℤ) : NumberField.RingOfIntegers ℚ)} := by
      rw [place_asIdeal_eq, hp3]; rfl
    exact C36_LFunction_ppow_of_local 3 Nat.prime_three v hp3
      (fun j hj => C36_local_of_val v 3 (by decide) (C36_Δval_three v hv) j hj) k hk




/- ===================== C27: y^2 = x^3 - 27 has the same L-coefficients as 36a1 ===================== -/
open Finset

theorem c27_neg3_ne (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) : (-3 : ZMod p) ≠ 0 := by
  intro h
  have h3 : ((3 : ℕ) : ZMod p) = 0 := by
    have := congrArg Neg.neg h; push_cast; simpa using this
  rw [ZMod.natCast_eq_zero_iff] at h3
  have := Nat.le_of_dvd (by norm_num) h3; omega

theorem c27_chi_neg3 (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (h3 : p % 3 = 1) :
    quadraticChar (ZMod p) (-3) = 1 := by
  obtain ⟨γ, hγ1, hinj, -⟩ := c36_exists_gen p
  have hm3 : (p - 1) / 3 * 3 = p - 1 := by omega
  have hω3 : (γ ^ ((p - 1) / 3)) ^ 3 = 1 := by rw [← pow_mul, hm3, hγ1]
  have hω1 : γ ^ ((p - 1) / 3) ≠ 1 := by
    intro h
    have := hinj ((p - 1) / 3) 0 (by omega) (by omega) (by rw [pow_zero]; exact h)
    omega
  set ω := γ ^ ((p - 1) / 3)
  have hq : ω ^ 2 + ω + 1 = 0 := by
    have : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hω3
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) hω1
    · exact h
  have hsq : (2 * ω + 1) ^ 2 = -3 := by linear_combination 4 * hq
  have hne : 2 * ω + 1 ≠ 0 := by
    intro h; apply c27_neg3_ne p hp5; rw [← hsq, h]; ring
  rw [← hsq]; exact quadraticChar_sq_one' hne

theorem c27_cnt (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (b : ZMod p) :
    ((univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + b).card : ℤ) =
      ∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 + b) + 1) := by
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  rw [card_filter, Fintype.sum_prod_type]
  push_cast
  refine sum_congr rfl fun x _ => ?_
  rw [← quadraticChar_card_sqrts hF (x ^ 3 + b), Set.toFinset_setOf]
  push_cast [card_filter]
  rfl

theorem c27_sum (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + (-27)) =
      quadraticChar (ZMod p) (-3) * ∑ u : ZMod p, quadraticChar (ZMod p) (u ^ 3 + 1) := by
  have hn := c27_neg3_ne p hp5
  rw [mul_sum]
  refine (Fintype.sum_equiv (Equiv.mulLeft₀ (-3) hn) _ _ fun t => ?_).symm
  show _ = quadraticChar (ZMod p) (((-3) * t) ^ 3 + (-27))
  rw [show ((-3 : ZMod p) * t) ^ 3 + (-27) = (-3) ^ 2 * ((-3) * (t ^ 3 + 1)) by ring, map_mul,
    quadraticChar_sq_one' hn, one_mul, map_mul]

theorem c27_count_eq (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) :
    (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + (-27)).card =
      (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + 1).card := by
  have hp2 : p ≠ 2 := by omega
  have e : ((univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + (-27)).card : ℤ) =
      (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + 1).card := by
    rw [c27_cnt p hp2, c27_cnt p hp2, sum_add_distrib, sum_add_distrib, c27_sum p hp5]
    have h : p % 3 = 1 ∨ p % 3 = 2 := by
      have : ¬ 3 ∣ p := by
        intro h3
        rcases hp.out.eq_one_or_self_of_dvd 3 h3 with h | h <;> omega
      omega
    rcases h with h | h
    · rw [c27_chi_neg3 p hp5 h, one_mul]
    · have hc := card_inert p h
      have := c27_cnt p hp2 1
      rw [hc, sum_add_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one] at this
      have hS : ∑ u : ZMod p, quadraticChar (ZMod p) (u ^ 3 + 1) = 0 := by linarith
      rw [hS]; simp
  exact_mod_cast e

open IsDedekindDomain IsDiscreteValuationRing WithZero

def C27Q : WeierstrassCurve ℚ := ⟨0, 0, 0, 0, -27⟩

theorem C27Q_Δ : C27Q.Δ = -314928 := by
  simp [C27Q, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]; norm_num

theorem C27Q_c₄ : C27Q.c₄ = 0 := by
  simp [C27Q, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]

instance C27_isIntegral (w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :
    WeierstrassCurve.IsIntegral (w.adicCompletionIntegers ℚ) (C27Q.baseChange (w.adicCompletion ℚ)) :=
  ⟨⟨⟨0, 0, 0, 0, -27⟩, by
    ext <;> simp [C27Q, WeierstrassCurve.baseChange, WeierstrassCurve.map] <;> (try norm_cast) <;> (try simp only [map_neg, map_ofNat]) <;> (try rfl)⟩⟩

theorem C27_hm (w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (h2 : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal)
    (h3 : ((3 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal) :
    ((-314928 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal := by
  intro h
  have h' : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 4 * ((3 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 9
      ∈ w.asIdeal := by
    have := w.asIdeal.neg_mem h; push_cast at this ⊢; norm_num at this ⊢; exact this
  rcases w.isPrime.mem_or_mem h' with a | a
  · exact h2 (w.isPrime.mem_of_pow_mem 4 a)
  · exact h3 (w.isPrime.mem_of_pow_mem 9 a)

theorem C27_good (w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (h2 : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal)
    (h3 : ((3 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal) :
    ((C27Q.baseChange (w.adicCompletion ℚ)).minimal (w.adicCompletionIntegers ℚ)).HasGoodReduction
      (w.adicCompletionIntegers ℚ) := by
  have hm := C27_hm w h2 h3
  have hΔ : HeightOneSpectrum.valuation (w.adicCompletion ℚ)
      (maximalIdeal (w.adicCompletionIntegers ℚ)) (C27Q.baseChange (w.adicCompletion ℚ)).Δ = 1 := by
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, C27Q_Δ]
    simpa using dvr_val_unit w hm
  have hm' := WeierstrassCurve.valuation_Δ_minimal_eq_one _ _ hΔ
  exact WeierstrassCurve.hasGoodReduction_of_valuation_Δ_eq_one _ _ hm'

open WeierstrassCurve IsDedekindDomain in
theorem C27_red_count_ge5 (p : ℕ) [hpF : Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    let w := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hpF.out⟩
    Nat.card (((C27Q.baseChange (w.adicCompletion ℚ)).minimal (w.adicCompletionIntegers ℚ)).reduction
        (w.adicCompletionIntegers ℚ)).toAffine.Point =
      (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + (-27)).card + 1 := by
  intro w
  have hpv : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) = p :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hnot : ∀ q : ℕ, q.Prime → q ≠ p → ((q : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal := by
    intro q hq hqp hd
    rw [int_mem_place_iff, hpv] at hd
    exact hqp ((Nat.prime_dvd_prime_iff_eq hpF.out hq).1 (by exact_mod_cast hd)).symm
  have hodd := hnot 2 Nat.prime_two (Ne.symm hp2)
  have h3n := hnot 3 Nat.prime_three (Ne.symm hp3)
  have hgood := C27_good w hodd h3n
  have hm := C27_hm w hodd h3n
  let R := w.adicCompletionIntegers ℚ
  let K := w.adicCompletion ℚ
  let W' : WeierstrassCurve R := ⟨0, 0, 0, 0, -27⟩
  have hEq : W'.baseChange K = C27Q.baseChange K := by
    ext <;> simp [W', C27Q, WeierstrassCurve.baseChange, WeierstrassCurve.map] <;> (try norm_cast) <;> (try simp only [map_neg, map_ofNat]) <;> (try rfl)
  have hcardR : Nat.card (IsLocalRing.ResidueField R) = p := by
    rw [card_residueField_adicCompletionIntegers_rat, hpv]
  haveI : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (by rw [hcardR]; exact hpF.out.ne_zero)
  letI : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
  classical
  have hK : Fintype.card (IsLocalRing.ResidueField R) = p := by rw [← Nat.card_eq_fintype_card, hcardR]
  let iso := ringEquivZModOfCard hK
  let E : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, 0, -27⟩
  have hmapE : (W'.map (IsLocalRing.residue R)).map (iso : IsLocalRing.ResidueField R →+* ZMod p) = E := by
    ext <;> simp [W', E, WeierstrassCurve.map] <;> (try norm_cast) <;> (try simp only [map_neg, map_ofNat]) <;> (try rfl)
  have h64p : (-314928 : ZMod p) ≠ 0 := by
    intro h
    have h0 : ((2 ^ 4 * 3 ^ 9 : ℕ) : ZMod p) = 0 := by
      have : (314928 : ZMod p) = 0 := by simpa using congrArg Neg.neg h
      push_cast; norm_num; exact this
    rw [ZMod.natCast_eq_zero_iff] at h0
    rcases (Nat.Prime.dvd_mul hpF.out).1 h0 with d | d
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hpF.out Nat.prime_two).1 (hpF.out.dvd_of_dvd_pow d))
    · exact hp3 ((Nat.prime_dvd_prime_iff_eq hpF.out Nat.prime_three).1 (hpF.out.dvd_of_dvd_pow d))
  have hEΔ : E.Δ = -314928 := by simp [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]; norm_num
  haveI hEell : E.IsElliptic := (E.isElliptic_iff).2 (by rw [hEΔ]; exact Ne.isUnit h64p)
  haveI hW'ell : (W'.map (IsLocalRing.residue R)).IsElliptic := by
    refine ((W'.map (IsLocalRing.residue R)).isElliptic_iff).2 (Ne.isUnit ?_)
    intro h0
    have := congrArg (iso : IsLocalRing.ResidueField R →+* ZMod p) h0
    rw [map_zero, ← WeierstrassCurve.map_Δ, hmapE, hEΔ] at this
    exact h64p this
  haveI hmapell : ((W'.map (IsLocalRing.residue R)).map (iso : IsLocalRing.ResidueField R →+* ZMod p)).IsElliptic := by
    rw [hmapE]; exact hEell
  haveI : (((C27Q.baseChange K).minimal R).reduction R).IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction R).1 hgood
  haveI : IsIntegral R (W'.baseChange K) := by rw [hEq]; infer_instance
  haveI : (((W'.baseChange K).minimal R).reduction R).IsElliptic := by
    have := hgood; rw [← hEq] at this; exact (hasGoodReduction_iff_isElliptic_reduction R).1 this
  have hW : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (W'.baseChange K).Δ = 1 := by
    rw [hEq]
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, C27Q_Δ]
    simpa using dvr_val_unit w hm
  have hv2 : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (2 : K) = 1 := by
    simpa using dvr_val_unit w hodd
  have hv3 : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (3 : K) = 1 := by
    simpa using dvr_val_unit w h3n
  have J := card_point_minimal_reduction R W' hW hv2 hv3
  have T := card_point_eq_zmod hK (W'.map (IsLocalRing.residue R))
  have L : Nat.card (((C27Q.baseChange K).minimal R).reduction R).toAffine.Point =
      Nat.card (((W'.baseChange K).minimal R).reduction R).toAffine.Point := by rw [hEq]
  have M : Nat.card ((W'.map (IsLocalRing.residue R)).map
      (iso : IsLocalRing.ResidueField R →+* ZMod p)).toAffine.Point = Nat.card E.toAffine.Point := by
    rw [hmapE]
  refine L.trans ((J.trans T).trans (M.trans ?_))
  rw [card_point_eq_equation_succ E, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 2
  apply Finset.filter_congr
  intro xy _
  simp [E, WeierstrassCurve.Affine.equation_iff]
  try (constructor <;> intro h <;> linear_combination h)

theorem C27_hprime (p : ℕ) [hpF : Fact p.Prime] (hp5 : 5 ≤ p) :
    C27Q.LFunction p = (p : ℤ) -
      ((Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + (-27)).card : ℤ) := by
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hpF.out⟩
  have hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hnot : ∀ q : ℕ, q.Prime → q ≠ p → ((q : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
    intro q hq hqp hd
    rw [int_mem_place_iff, hpv] at hd
    exact hqp ((Nat.prime_dvd_prime_iff_eq hpF.out hq).1 (by exact_mod_cast hd)).symm
  have h2 := hnot 2 Nat.prime_two (Ne.symm hp2)
  have h3 := hnot 3 Nat.prime_three (Ne.symm hp3)
  have h := WeierstrassCurve.LFunction_apply_prime_of_good C27Q v (C27_good v h2 h3)
  rw [hpv] at h
  have hc := C27_red_count_ge5 p hp2 hp3
  simp only at hc
  rw [h, hc]
  push_cast
  ring

theorem C27_Δval_two (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (C27Q.baseChange (v.adicCompletion ℚ)).Δ
          = exp (-(4 : ℤ)) := by
  have h3 : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) 3 = 1 := by
    have := dvr_val_unit v (s := 3) (by rw [hv, Ideal.mem_span_singleton]; rintro ⟨c, hc⟩; have := congrArg Rat.ringOfIntegersEquiv hc; simp only [map_mul, map_ofNat, map_intCast, Int.cast_ofNat] at this; omega)
    simpa using this
  have h2 := dvr_val_two v hv
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, C27Q_Δ, map_neg, map_ofNat]
  rw [show (314928 : v.adicCompletion ℚ) = 2 ^ 4 * 3 ^ 9 by norm_num, Valuation.map_neg, map_mul,
    map_pow, map_pow, h2, h3, one_pow, mul_one, ← WithZero.exp_nsmul]
  norm_num

theorem C27_Δval_three (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hv : v.asIdeal = Ideal.span {((3 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (C27Q.baseChange (v.adicCompletion ℚ)).Δ
          = exp (-(9 : ℤ)) := by
  have h2 : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) 2 = 1 := by
    have := dvr_val_unit v (s := 2) (by rw [hv, Ideal.mem_span_singleton]; rintro ⟨c, hc⟩; have := congrArg Rat.ringOfIntegersEquiv hc; simp only [map_mul, map_ofNat, map_intCast, Int.cast_ofNat] at this; omega)
    simpa using this
  have h3 := dvr_val_three v hv
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, C27Q_Δ, map_neg, map_ofNat]
  rw [show (314928 : v.adicCompletion ℚ) = 2 ^ 4 * 3 ^ 9 by norm_num, Valuation.map_neg, map_mul,
    map_pow, map_pow, h2, h3, one_pow, one_mul, ← WithZero.exp_nsmul]
  norm_num

theorem C27_c4_bc (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :
    (C27Q.baseChange (v.adicCompletion ℚ)).c₄ = 0 := by
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, C27Q_c₄, map_zero]

theorem C27_local_of_val (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) (n : ℤ)
    (hn : ¬ (12 : ℤ) ∣ n)
    (hΔ : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (C27Q.baseChange (v.adicCompletion ℚ)).Δ
          = exp (-n)) (k : ℕ) (hk : 1 ≤ k) :
    (C27Q.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ)
      (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ^ k) = 0 := by
  have hm := not_mult_minimal_c4 (v.adicCompletionIntegers ℚ) _ (C27_c4_bc v)
  refine WeierstrassCurve.localEulerFactor_ppow_of_additive _ _
    (not_good_minimal_gen _ _ n hn hΔ) hm (fun h => hm h.toHasMultiplicativeReduction) ?_ k hk
  rw [card_residueField_adicCompletionIntegers_rat]
  exact (Rat.HeightOneSpectrum.primesEquiv v).2.one_lt

theorem C27_LFunction_ppow_of_local (p : ℕ) (hp : p.Prime)
    (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p)
    (hloc : ∀ k, 1 ≤ k → (C27Q.baseChange (v.adicCompletion ℚ)).localEulerFactor
      (v.adicCompletionIntegers ℚ)
      (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ^ k) = 0)
    (k : ℕ) (hk : 1 ≤ k) : C27Q.LFunction (p ^ k) = 0 := by
  have hcard := fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) =>
    card_residueField_adicCompletionIntegers_rat w
  have hq : ∀ w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      1 < Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ)) := fun w => by
    rw [hcard w]; exact (Rat.HeightOneSpectrum.primesEquiv w).2.one_lt
  unfold WeierstrassCurve.LFunction
  rw [eulerProduct_apply_ppow_single _ ?hf ?h1 hp v ?ht k]
  · have := hloc k hk
    rwa [hcard v, hpv] at this
  · intro n
    refine WeierstrassCurve.cofinite_trivial_of_card_tendsto
      (fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => (w.adicCompletionIntegers ℚ))
      (fun w => w.adicCompletion ℚ) (fun w => C27Q.baseChange (w.adicCompletion ℚ)) hq ?_ n
    intro m
    have hfin : {q : Nat.Primes | (q : ℕ) ≤ m}.Finite :=
      ((Set.finite_Iic m).preimage (Subtype.val_injective.injOn))
    refine (hfin.preimage (Rat.HeightOneSpectrum.primesEquiv.injective.injOn)).subset ?_
    intro w hw
    simpa [hcard w] using hw
  · intro w
    exact WeierstrassCurve.localEulerFactor_apply_one _ _
  · intro w hw j hj
    apply WeierstrassCurve.localEulerFactor_apply_of_not_pow _ _ (hq w)
    rintro ⟨i, hi⟩
    rw [hcard w] at hi
    have hwp := (Rat.HeightOneSpectrum.primesEquiv w).2
    have hi0 : i ≠ 0 := by
      rintro rfl
      simp at hi
      have := Nat.one_lt_pow (Nat.one_le_iff_ne_zero.mp hj) hp.one_lt
      omega
    have hdvd : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) ∣ p ^ j := hi ▸ dvd_pow_self _ hi0
    have h2 := (Nat.prime_dvd_prime_iff_eq hwp hp).1 (hwp.dvd_of_dvd_pow hdvd)
    exact hw (Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext (h2.trans hpv.symm)))

theorem C27_LFunction_bad (p : ℕ) (hp : p = 2 ∨ p = 3) (k : ℕ) (hk : 1 ≤ k) :
    C27Q.LFunction (p ^ k) = 0 := by
  rcases hp with rfl | rfl
  · set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm
      (⟨2, Nat.prime_two⟩ : Nat.Primes)
    have hp2 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 2 :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)} := by
      rw [place_asIdeal_eq, hp2]; rfl
    exact C27_LFunction_ppow_of_local 2 Nat.prime_two v hp2
      (fun j hj => C27_local_of_val v 4 (by decide) (C27_Δval_two v hv) j hj) k hk
  · set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm
      (⟨3, Nat.prime_three⟩ : Nat.Primes)
    have hp3 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 3 :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have hv : v.asIdeal = Ideal.span {((3 : ℤ) : NumberField.RingOfIntegers ℚ)} := by
      rw [place_asIdeal_eq, hp3]; rfl
    exact C27_LFunction_ppow_of_local 3 Nat.prime_three v hp3
      (fun j hj => C27_local_of_val v 9 (by decide) (C27_Δval_three v hv) j hj) k hk

theorem C27_LFunction_rec (p : ℕ) (hp : p.Prime) (k : ℕ) :
    C27Q.LFunction (p ^ (k + 2)) =
      C27Q.LFunction p * C27Q.LFunction (p ^ (k + 1)) -
        (if p = 2 ∨ p = 3 then 0 else (p : ℤ)) * C27Q.LFunction (p ^ k) := by
  by_cases hb : p = 2 ∨ p = 3
  · rw [if_pos hb, C27_LFunction_bad p hb (k + 2) (by omega), C27_LFunction_bad p hb (k + 1) (by omega)]; simp
  · rw [if_neg hb]
    push_neg at hb
    set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm (⟨p, hp⟩ : Nat.Primes)
    have hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have hnot : ∀ q : ℕ, q.Prime → q ≠ p → ((q : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
      intro q hq hqp hd
      rw [int_mem_place_iff, hpv] at hd
      exact hqp ((Nat.prime_dvd_prime_iff_eq hp hq).1 (by exact_mod_cast hd)).symm
    have h2 := hnot 2 Nat.prime_two (Ne.symm hb.1)
    have h3 := hnot 3 Nat.prime_three (Ne.symm hb.2)
    have := WeierstrassCurve.LFunction_rec_of_good C27Q v (C27_good v h2 h3) k
    simpa only [hpv] using this

theorem C27_LFunction_eq (n : ℕ) : C27Q.LFunction n = C36Q.LFunction n := by
  have h := eq_of_recursion (WeierstrassCurve.LFunction_isMultiplicative C27Q)
    (WeierstrassCurve.LFunction_isMultiplicative C36Q)
    (fun p => if p = 2 ∨ p = 3 then 0 else (p : ℤ)) ?_ (fun p hp k => C27_LFunction_rec p hp k)
    (fun p hp k => C36_LFunction_rec C36_LFunction_bad p hp k)
  · rw [h]
  · intro p hp
    haveI := Fact.mk hp
    by_cases hb : p = 2 ∨ p = 3
    · have a := C27_LFunction_bad p hb 1 le_rfl
      have b := C36_LFunction_bad p hb 1 le_rfl
      rw [pow_one] at a b
      rw [a, b]
    · have hp5 : 5 ≤ p := by
        by_contra hlt
        have h2 := hp.two_le
        have : p = 2 ∨ p = 3 ∨ p = 4 := by omega
        rcases this with rfl | rfl | rfl
        · exact hb (Or.inl rfl)
        · exact hb (Or.inr rfl)
        · exact absurd hp (by norm_num)
      rw [C27_hprime p hp5, (c36_hprime_ge5 p hp5).trans (c36_prime p hp5), c27_count_eq p hp5]



/- ===================== 36a2 (C15) and 36a4 (C135): rank 0 and L = L(36a1) ===================== -/
open IsDedekindDomain IsDiscreteValuationRing WithZero Finset

def C15Q : WeierstrassCurve ℚ := ⟨0, 0, 0, -15, 22⟩
def C135Q : WeierstrassCurve ℚ := ⟨0, 0, 0, -135, -594⟩

namespace C15R
open WeierstrassCurve WeierstrassCurve.Affine

def E : WeierstrassCurve.Affine ℚ := C15Q.toAffine

/-- pulled back from 36a1 by the 2-isogeny u = x - 2 : (u, y) ↦ (y²/(4u²) - 1, y(-3-u²)/(8u²)) -/
theorem rat_points (x y : ℚ) (h : y ^ 2 = x ^ 3 - 15 * x + 22) :
    (x = 2 ∧ y = 0) ∨ (x = -1 ∧ (y = 6 ∨ y = -6)) ∨ (x = 3 ∧ (y = 2 ∨ y = -2)) := by
  by_cases hu : x - 2 = 0
  · left
    have hx : x = 2 := by linarith
    subst hx
    refine ⟨rfl, ?_⟩
    have : y ^ 2 = 0 := by linear_combination h
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  · right
    have hd : 4 * (x - 2) ^ 2 ≠ 0 := mul_ne_zero four_ne_zero (pow_ne_zero 2 hu)
    have hY : (y * (-3 - (x - 2) ^ 2) / (8 * (x - 2) ^ 2)) ^ 2 =
        (y ^ 2 / (4 * (x - 2) ^ 2) - 1) ^ 3 + 1 := by
      rw [div_pow, mul_pow, h]; field_simp; ring
    rcases C36D.rat_points _ _ hY with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · exfalso
      have e1 : y ^ 2 / (4 * (x - 2) ^ 2) = 0 := by linarith
      rw [div_eq_iff hd] at e1
      have hQ : (x - 2) * (x ^ 2 + 2 * x - 11) = 0 := by linear_combination e1 - h
      rcases mul_eq_zero.1 hQ with h0 | h0
      · exact hu h0
      · exact C36D.rat_sq_ne_three ((x + 1) / 2) (by linear_combination (1 / 4 : ℚ) * h0)
    · have e1 : y ^ 2 / (4 * (x - 2) ^ 2) = 1 := by linarith
      rw [div_eq_iff hd] at e1
      have hQ : (x - 2) * ((x - 3) * (x + 1)) = 0 := by linear_combination e1 - h
      rcases mul_eq_zero.1 hQ with h0 | h0
      · exact absurd h0 hu
      rcases mul_eq_zero.1 h0 with h0 | h0
      · right
        have hx : x = 3 := by linarith
        subst hx
        refine ⟨rfl, ?_⟩
        have : (y - 2) * (y + 2) = 0 := by linear_combination h
        rcases mul_eq_zero.1 this with h2 | h2
        · left; linarith
        · right; linarith
      · left
        have hx : x = -1 := by linarith
        subst hx
        refine ⟨rfl, ?_⟩
        have : (y - 6) * (y + 6) = 0 := by linear_combination h
        rcases mul_eq_zero.1 this with h2 | h2
        · left; linarith
        · right; linarith
    · exfalso
      have e1 : y ^ 2 / (4 * (x - 2) ^ 2) = 3 := by linarith
      rw [div_eq_iff hd] at e1
      have hQ : (x - 2) * (x ^ 2 - 10 * x + 13) = 0 := by linear_combination e1 - h
      rcases mul_eq_zero.1 hQ with h0 | h0
      · exact hu h0
      · exact C36D.rat_sq_ne_three ((x - 5) / 2) (by linear_combination (1 / 4 : ℚ) * h0)

/-- the six rational points of 36a2 -/
def S : Finset (Option (ℚ × ℚ)) :=
  {none, some (2, 0), some (-1, 6), some (-1, -6), some (3, 2), some (3, -2)}

def g : E.Point → {o : Option (ℚ × ℚ) // o ∈ S}
  | .zero => ⟨none, by simp [S]⟩
  | @Point.some _ _ _ x y h => ⟨some (x, y), by
      have he := (WeierstrassCurve.Affine.equation_iff _ _).1 h.1
      simp [E, C15Q] at he
      rcases rat_points x y (by linear_combination he) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> simp [S]⟩

theorem g_inj : Function.Injective g := by
  intro P Q hPQ
  rcases P with _ | ⟨x, y, h⟩ <;> rcases Q with _ | ⟨x', y', h'⟩
  · rfl
  · exact absurd (congrArg Subtype.val hPQ) (by simp [g])
  · exact absurd (congrArg Subtype.val hPQ) (by simp [g])
  · simp only [g, Subtype.mk.injEq, Option.some.injEq, Prod.mk.injEq] at hPQ
    obtain ⟨rfl, rfl⟩ := hPQ
    rfl

instance : Finite E.Point := Finite.of_injective g g_inj

theorem rank_zero : Module.finrank ℤ E.Point = 0 := by
  apply Module.finrank_eq_zero_of_rank_eq_zero
  rw [rank_eq_zero_iff]
  intro P
  refine ⟨(addOrderOf P : ℤ), ?_, ?_⟩
  · exact_mod_cast (addOrderOf_pos P).ne'
  · rw [natCast_zsmul]; exact addOrderOf_nsmul_eq_zero P
end C15R

namespace C135R
open WeierstrassCurve WeierstrassCurve.Affine

def E : WeierstrassCurve.Affine ℚ := C135Q.toAffine

/-- pulled back from 36a3 (y² = x³ - 27) by the 2-isogeny u = x + 6 :
(u, y) ↦ (y²/(4u²) + 3, y(-27-u²)/(8u²)) -/
theorem rat_points (x y : ℚ) (h : y ^ 2 = x ^ 3 - 135 * x - 594) : x = -6 ∧ y = 0 := by
  by_cases hu : x + 6 = 0
  · have hx : x = -6 := by linarith
    subst hx
    refine ⟨rfl, ?_⟩
    have : y ^ 2 = 0 := by linear_combination h
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  · exfalso
    have hd : 4 * (x + 6) ^ 2 ≠ 0 := mul_ne_zero four_ne_zero (pow_ne_zero 2 hu)
    have hY : (y * (-27 - (x + 6) ^ 2) / (8 * (x + 6) ^ 2)) ^ 2 =
        (y ^ 2 / (4 * (x + 6) ^ 2) + 3) ^ 3 - 27 := by
      rw [div_pow, mul_pow, h]; field_simp; ring
    obtain ⟨h1, _⟩ := C27R.rat_points _ _ hY
    have e1 : y ^ 2 / (4 * (x + 6) ^ 2) = 0 := by linarith
    rw [div_eq_iff hd] at e1
    have hQ : (x + 6) * (x ^ 2 - 6 * x - 99) = 0 := by linear_combination e1 - h
    rcases mul_eq_zero.1 hQ with h0 | h0
    · exact hu h0
    · exact C36D.rat_sq_ne_three ((x - 3) / 6) (by linear_combination (1 / 36 : ℚ) * h0)

def S : Finset (Option (ℚ × ℚ)) := {none, some (-6, 0)}

def g : E.Point → {o : Option (ℚ × ℚ) // o ∈ S}
  | .zero => ⟨none, by simp [S]⟩
  | @Point.some _ _ _ x y h => ⟨some (x, y), by
      have he := (WeierstrassCurve.Affine.equation_iff _ _).1 h.1
      simp [E, C135Q] at he
      obtain ⟨rfl, rfl⟩ := rat_points x y (by linear_combination he)
      simp [S]⟩

theorem g_inj : Function.Injective g := by
  intro P Q hPQ
  rcases P with _ | ⟨x, y, h⟩ <;> rcases Q with _ | ⟨x', y', h'⟩
  · rfl
  · exact absurd (congrArg Subtype.val hPQ) (by simp [g])
  · exact absurd (congrArg Subtype.val hPQ) (by simp [g])
  · simp only [g, Subtype.mk.injEq, Option.some.injEq, Prod.mk.injEq] at hPQ
    obtain ⟨rfl, rfl⟩ := hPQ
    rfl

instance : Finite E.Point := Finite.of_injective g g_inj

theorem rank_zero : Module.finrank ℤ E.Point = 0 := by
  apply Module.finrank_eq_zero_of_rank_eq_zero
  rw [rank_eq_zero_iff]
  intro P
  refine ⟨(addOrderOf P : ℤ), ?_, ?_⟩
  · exact_mod_cast (addOrderOf_pos P).ne'
  · rw [natCast_zsmul]; exact addOrderOf_nsmul_eq_zero P
end C135R

/- ---------- the 2-isogeny character-sum identity over F_p ---------- -/

theorem isog_inv_pt {F : Type*} [Field F] {a b : F} (hb : b ≠ 0) (h2inv : (2 : F) * 2⁻¹ = 1)
    (X w : F) (hw : w ^ 2 = (X - a) ^ 2 - 4 * b) :
    (X - a + w) * 2⁻¹ ≠ 0 ∧ b / ((X - a + w) * 2⁻¹) = (X - a - w) * 2⁻¹ := by
  have key : (X - a - w) * 2⁻¹ * ((X - a + w) * 2⁻¹) = b := by
    linear_combination (-((2 : F)⁻¹) ^ 2) * hw + b * (1 + 2 * (2 : F)⁻¹) * h2inv
  have hu : (X - a + w) * 2⁻¹ ≠ 0 := by
    intro h0; rw [h0, mul_zero] at key; exact hb key.symm
  exact ⟨hu, by rw [div_eq_iff hu]; exact key.symm⟩

theorem isog_sum (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (a b : ZMod p) (hb : b ≠ 0) :
    ∑ u : ZMod p, quadraticChar (ZMod p) (u ^ 3 + a * u ^ 2 + b * u) =
      ∑ X : ZMod p, quadraticChar (ZMod p) (X ^ 3 - 2 * a * X ^ 2 + (a ^ 2 - 4 * b) * X) := by
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 h')
  have h2inv : (2 : ZMod p) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
  have L : ∑ u : ZMod p, quadraticChar (ZMod p) (u ^ 3 + a * u ^ 2 + b * u) =
      ∑ u ∈ univ.filter (fun u : ZMod p => u ≠ 0), quadraticChar (ZMod p) (u + a + b / u) := by
    rw [← Finset.sum_filter_of_ne (p := fun u : ZMod p => u ≠ 0)
      (fun u _ h => by rintro rfl; simp at h)]
    refine sum_congr rfl fun u hu => ?_
    have hu : u ≠ 0 := (mem_filter.1 hu).2
    rw [show u ^ 3 + a * u ^ 2 + b * u = u ^ 2 * (u + a + b / u) by field_simp <;> ring, map_mul,
      quadraticChar_sq_one' hu, one_mul]
  have P : ∑ xw ∈ univ.filter (fun xw : ZMod p × ZMod p => xw.2 ^ 2 = (xw.1 - a) ^ 2 - 4 * b),
      quadraticChar (ZMod p) xw.1 =
      ∑ X : ZMod p, quadraticChar (ZMod p) X * (quadraticChar (ZMod p) ((X - a) ^ 2 - 4 * b) + 1) := by
    rw [sum_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun X _ => ?_
    rw [← sum_filter]; dsimp only; rw [sum_const, nsmul_eq_mul, mul_comm, ← quadraticChar_card_sqrts hF]
    first
      | rfl
      | (congr 2; ext w; simp)
      | simp [Set.toFinset_setOf]
  have B : ∑ u ∈ univ.filter (fun u : ZMod p => u ≠ 0), quadraticChar (ZMod p) (u + a + b / u) =
      ∑ xw ∈ univ.filter (fun xw : ZMod p × ZMod p => xw.2 ^ 2 = (xw.1 - a) ^ 2 - 4 * b),
        quadraticChar (ZMod p) xw.1 := by
    refine Finset.sum_nbij' (fun u => (u + a + b / u, u - b / u))
      (fun xw => (xw.1 - a + xw.2) * 2⁻¹) ?_ ?_ ?_ ?_ (fun u _ => rfl)
    · intro u hu
      have hu : u ≠ 0 := (mem_filter.1 hu).2
      simp only [mem_filter, mem_univ, true_and]
      field_simp; ring
    · intro xw hxw
      have hw : xw.2 ^ 2 = (xw.1 - a) ^ 2 - 4 * b := (mem_filter.1 hxw).2
      simp only [mem_filter, mem_univ, true_and]
      exact (isog_inv_pt hb h2inv xw.1 xw.2 hw).1
    · intro u hu
      have hu : u ≠ 0 := (mem_filter.1 hu).2
      try simp only
      linear_combination u * h2inv
    · intro xw hxw
      have hw : xw.2 ^ 2 = (xw.1 - a) ^ 2 - 4 * b := (mem_filter.1 hxw).2
      obtain ⟨-, hbu⟩ := isog_inv_pt hb h2inv xw.1 xw.2 hw
      try simp only
      rw [hbu]
      ext
      · simp only; linear_combination (xw.1 - a) * h2inv
      · simp only; linear_combination xw.2 * h2inv
  have R : ∑ X : ZMod p, quadraticChar (ZMod p) (X ^ 3 - 2 * a * X ^ 2 + (a ^ 2 - 4 * b) * X) =
      ∑ X : ZMod p, quadraticChar (ZMod p) X * (quadraticChar (ZMod p) ((X - a) ^ 2 - 4 * b) + 1) := by
    simp only [mul_add, mul_one, sum_add_distrib, quadraticChar_sum_zero hF, add_zero]
    refine sum_congr rfl fun X _ => ?_
    rw [show X ^ 3 - 2 * a * X ^ 2 + (a ^ 2 - 4 * b) * X = X * ((X - a) ^ 2 - 4 * b) by ring, map_mul]
  rw [R, ← P, L, B]

theorem c15_three_ne (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) : (3 : ZMod p) ≠ 0 :=
  fun h => c27_neg3_ne p hp5 (by rw [h, neg_zero])

theorem c15_sum (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - 15 * x + 22) =
      ∑ u : ZMod p, quadraticChar (ZMod p) (u ^ 3 + 1) := by
  have hp2 : p ≠ 2 := by omega
  have I := isog_sum p hp2 (-3) 3 (c15_three_ne p hp5)
  calc ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - 15 * x + 22)
      = ∑ X : ZMod p, quadraticChar (ZMod p) (X ^ 3 - 2 * (-3) * X ^ 2 + ((-3) ^ 2 - 4 * 3) * X) :=
        Fintype.sum_equiv (Equiv.subRight (2 : ZMod p)) _ _ (fun x => by
          show _ = quadraticChar (ZMod p) ((x - 2) ^ 3 - 2 * (-3) * (x - 2) ^ 2 + ((-3) ^ 2 - 4 * 3) * (x - 2))
          congr 1; ring)
    _ = ∑ u : ZMod p, quadraticChar (ZMod p) (u ^ 3 + (-3) * u ^ 2 + 3 * u) := I.symm
    _ = ∑ u : ZMod p, quadraticChar (ZMod p) (u ^ 3 + 1) :=
        (Fintype.sum_equiv (Equiv.addRight (1 : ZMod p)) _ _ (fun x => by
          show quadraticChar (ZMod p) (x ^ 3 + 1) = quadraticChar (ZMod p) ((x + 1) ^ 3 + (-3) * (x + 1) ^ 2 + 3 * (x + 1))
          congr 1; ring)).symm

theorem c135_sum (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - 135 * x - 594) =
      quadraticChar (ZMod p) (-3) * ∑ u : ZMod p, quadraticChar (ZMod p) (u ^ 3 - 15 * u + 22) := by
  have hn := c27_neg3_ne p hp5
  rw [mul_sum]
  refine (Fintype.sum_equiv (Equiv.mulLeft₀ (-3) hn) _ _ fun t => ?_).symm
  show _ = quadraticChar (ZMod p) (((-3) * t) ^ 3 - 135 * ((-3) * t) - 594)
  rw [show ((-3 : ZMod p) * t) ^ 3 - 135 * ((-3) * t) - 594 =
      (-3) ^ 2 * ((-3) * (t ^ 3 - 15 * t + 22)) by ring, map_mul,
    quadraticChar_sq_one' hn, one_mul, map_mul]

theorem c15_cnt (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ((univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - 15 * xy.1 + 22).card : ℤ) =
      ∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 - 15 * x + 22) + 1) := by
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  rw [card_filter, Fintype.sum_prod_type]
  push_cast
  refine sum_congr rfl fun x _ => ?_
  rw [← quadraticChar_card_sqrts hF (x ^ 3 - 15 * x + 22), Set.toFinset_setOf]
  push_cast [card_filter]
  rfl

theorem c135_cnt (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ((univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - 135 * xy.1 - 594).card : ℤ) =
      ∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 - 135 * x - 594) + 1) := by
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  rw [card_filter, Fintype.sum_prod_type]
  push_cast
  refine sum_congr rfl fun x _ => ?_
  rw [← quadraticChar_card_sqrts hF (x ^ 3 - 135 * x - 594), Set.toFinset_setOf]
  push_cast [card_filter]
  rfl

theorem c15_count_eq (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) :
    (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - 15 * xy.1 + 22).card =
      (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + 1).card := by
  have hp2 : p ≠ 2 := by omega
  have e : ((univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - 15 * xy.1 + 22).card : ℤ) =
      (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + 1).card := by
    rw [c15_cnt p hp2, c27_cnt p hp2, sum_add_distrib, sum_add_distrib, c15_sum p hp5]
  exact_mod_cast e

theorem c135_count_eq (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) :
    (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - 135 * xy.1 - 594).card =
      (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + 1).card := by
  have hp2 : p ≠ 2 := by omega
  rw [← c27_count_eq p hp5]
  have e : ((univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - 135 * xy.1 - 594).card : ℤ) =
      (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + (-27)).card := by
    rw [c135_cnt p hp2, c27_cnt p hp2, sum_add_distrib, sum_add_distrib, c135_sum p hp5,
      c15_sum p hp5, c27_sum p hp5]
  exact_mod_cast e

/- ---------- bad primes: not multiplicative from (v(Δ), v(c₄)) = (exp(-n), exp(-m)), n ≤ 3m ---------- -/
section c15red
variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

theorem nm_not_mult_vc (W : WeierstrassCurve K) (n m : ℤ) (hnm : n ≤ 3 * m)
    (hΔ : HeightOneSpectrum.valuation K (maximalIdeal R) W.Δ = exp (-n))
    (hc : HeightOneSpectrum.valuation K (maximalIdeal R) W.c₄ = exp (-m))
    (C : WeierstrassCurve.VariableChange K)
    (hc' : HeightOneSpectrum.valuation K (maximalIdeal R) (C • W).c₄ = 1) :
    ¬ HeightOneSpectrum.valuation K (maximalIdeal R) (C • W).Δ < 1 := by
  rw [WeierstrassCurve.variableChange_c₄, map_mul, map_pow, hc] at hc'
  rw [WeierstrassCurve.variableChange_Δ, map_mul, map_pow, hΔ]
  set x := HeightOneSpectrum.valuation K (maximalIdeal R) (C.u⁻¹ : Kˣ)
  have hx4 : x ^ 4 = exp m := by
    have e : exp (-m) * exp m = (1 : ℤᵐ⁰) := by rw [← WithZero.exp_add]; simp
    calc x ^ 4 = x ^ 4 * (exp (-m) * exp m) := by rw [e, mul_one]
      _ = (x ^ 4 * exp (-m)) * exp m := by rw [mul_assoc]
      _ = exp m := by rw [hc', one_mul]
  have hx12 : x ^ 12 = exp ((3 : ℕ) • m) := by
    rw [show (12 : ℕ) = 4 * 3 from rfl, pow_mul, hx4, ← WithZero.exp_nsmul]
  rw [hx12, ← WithZero.exp_add, not_lt, ← WithZero.exp_zero]
  exact WithZero.exp_le_exp.2 (by rw [nsmul_eq_mul]; push_cast; omega)

theorem nm_not_mult_minimal (W : WeierstrassCurve K) (n m : ℤ) (hnm : n ≤ 3 * m)
    (hΔ : HeightOneSpectrum.valuation K (maximalIdeal R) W.Δ = exp (-n))
    (hc : HeightOneSpectrum.valuation K (maximalIdeal R) W.c₄ = exp (-m)) :
    ¬ (W.minimal R).HasMultiplicativeReduction R := fun h =>
  nm_not_mult_vc R W n m hnm hΔ hc _ h.multiplicativeReduction h.badReduction
end c15red

/- ---------- C15Q: local data and L-coefficients ---------- -/
theorem C15Q_Δ : C15Q.Δ = 6912 := by
  simp [C15Q, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]; norm_num

theorem C15Q_c₄ : C15Q.c₄ = 720 := by
  simp [C15Q, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; norm_num

instance C15_isIntegral (w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :
    WeierstrassCurve.IsIntegral (w.adicCompletionIntegers ℚ) (C15Q.baseChange (w.adicCompletion ℚ)) :=
  ⟨⟨⟨0, 0, 0, -15, 22⟩, by
    ext <;> simp [C15Q, WeierstrassCurve.baseChange, WeierstrassCurve.map] <;> (try norm_cast) <;> (try simp only [map_neg, map_ofNat]) <;> (try rfl)⟩⟩

theorem C15_hm (w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (h2 : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal)
    (h3 : ((3 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal) :
    ((6912 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal := by
  intro h
  have h' : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 8 * ((3 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 3
      ∈ w.asIdeal := by
    push_cast at h ⊢; norm_num at h ⊢; exact h
  rcases w.isPrime.mem_or_mem h' with a | a
  · exact h2 (w.isPrime.mem_of_pow_mem 8 a)
  · exact h3 (w.isPrime.mem_of_pow_mem 3 a)

theorem C15_good (w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (h2 : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal)
    (h3 : ((3 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal) :
    ((C15Q.baseChange (w.adicCompletion ℚ)).minimal (w.adicCompletionIntegers ℚ)).HasGoodReduction
      (w.adicCompletionIntegers ℚ) := by
  have hm := C15_hm w h2 h3
  have hΔ : HeightOneSpectrum.valuation (w.adicCompletion ℚ)
      (maximalIdeal (w.adicCompletionIntegers ℚ)) (C15Q.baseChange (w.adicCompletion ℚ)).Δ = 1 := by
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, C15Q_Δ]
    simpa using dvr_val_unit w hm
  have hm' := WeierstrassCurve.valuation_Δ_minimal_eq_one _ _ hΔ
  exact WeierstrassCurve.hasGoodReduction_of_valuation_Δ_eq_one _ _ hm'

open WeierstrassCurve IsDedekindDomain in
theorem C15_red_count_ge5 (p : ℕ) [hpF : Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    let w := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hpF.out⟩
    Nat.card (((C15Q.baseChange (w.adicCompletion ℚ)).minimal (w.adicCompletionIntegers ℚ)).reduction
        (w.adicCompletionIntegers ℚ)).toAffine.Point =
      (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - 15 * xy.1 + 22).card + 1 := by
  intro w
  have hpv : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) = p :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hnot : ∀ q : ℕ, q.Prime → q ≠ p → ((q : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal := by
    intro q hq hqp hd
    rw [int_mem_place_iff, hpv] at hd
    exact hqp ((Nat.prime_dvd_prime_iff_eq hpF.out hq).1 (by exact_mod_cast hd)).symm
  have hodd := hnot 2 Nat.prime_two (Ne.symm hp2)
  have h3n := hnot 3 Nat.prime_three (Ne.symm hp3)
  have hgood := C15_good w hodd h3n
  have hm := C15_hm w hodd h3n
  let R := w.adicCompletionIntegers ℚ
  let K := w.adicCompletion ℚ
  let W' : WeierstrassCurve R := ⟨0, 0, 0, -15, 22⟩
  have hEq : W'.baseChange K = C15Q.baseChange K := by
    ext <;> simp [W', C15Q, WeierstrassCurve.baseChange, WeierstrassCurve.map] <;> (try norm_cast) <;> (try simp only [map_neg, map_ofNat]) <;> (try rfl)
  have hcardR : Nat.card (IsLocalRing.ResidueField R) = p := by
    rw [card_residueField_adicCompletionIntegers_rat, hpv]
  haveI : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (by rw [hcardR]; exact hpF.out.ne_zero)
  letI : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
  classical
  have hK : Fintype.card (IsLocalRing.ResidueField R) = p := by rw [← Nat.card_eq_fintype_card, hcardR]
  let iso := ringEquivZModOfCard hK
  let E : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, -15, 22⟩
  have hmapE : (W'.map (IsLocalRing.residue R)).map (iso : IsLocalRing.ResidueField R →+* ZMod p) = E := by
    ext <;> simp [W', E, WeierstrassCurve.map] <;> (try norm_cast) <;> (try simp only [map_neg, map_ofNat]) <;> (try rfl)
  have h64p : (6912 : ZMod p) ≠ 0 := by
    intro h
    have h0 : ((2 ^ 8 * 3 ^ 3 : ℕ) : ZMod p) = 0 := by
      push_cast; norm_num; exact h
    rw [ZMod.natCast_eq_zero_iff] at h0
    rcases (Nat.Prime.dvd_mul hpF.out).1 h0 with d | d
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hpF.out Nat.prime_two).1 (hpF.out.dvd_of_dvd_pow d))
    · exact hp3 ((Nat.prime_dvd_prime_iff_eq hpF.out Nat.prime_three).1 (hpF.out.dvd_of_dvd_pow d))
  have hEΔ : E.Δ = 6912 := by simp [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]; norm_num
  haveI hEell : E.IsElliptic := (E.isElliptic_iff).2 (by rw [hEΔ]; exact Ne.isUnit h64p)
  haveI hW'ell : (W'.map (IsLocalRing.residue R)).IsElliptic := by
    refine ((W'.map (IsLocalRing.residue R)).isElliptic_iff).2 (Ne.isUnit ?_)
    intro h0
    have := congrArg (iso : IsLocalRing.ResidueField R →+* ZMod p) h0
    rw [map_zero, ← WeierstrassCurve.map_Δ, hmapE, hEΔ] at this
    exact h64p this
  haveI hmapell : ((W'.map (IsLocalRing.residue R)).map (iso : IsLocalRing.ResidueField R →+* ZMod p)).IsElliptic := by
    rw [hmapE]; exact hEell
  haveI : (((C15Q.baseChange K).minimal R).reduction R).IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction R).1 hgood
  haveI : IsIntegral R (W'.baseChange K) := by rw [hEq]; infer_instance
  haveI : (((W'.baseChange K).minimal R).reduction R).IsElliptic := by
    have := hgood; rw [← hEq] at this; exact (hasGoodReduction_iff_isElliptic_reduction R).1 this
  have hW : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (W'.baseChange K).Δ = 1 := by
    rw [hEq]
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, C15Q_Δ]
    simpa using dvr_val_unit w hm
  have hv2 : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (2 : K) = 1 := by
    simpa using dvr_val_unit w hodd
  have hv3 : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (3 : K) = 1 := by
    simpa using dvr_val_unit w h3n
  have J := card_point_minimal_reduction R W' hW hv2 hv3
  have T := card_point_eq_zmod hK (W'.map (IsLocalRing.residue R))
  have L : Nat.card (((C15Q.baseChange K).minimal R).reduction R).toAffine.Point =
      Nat.card (((W'.baseChange K).minimal R).reduction R).toAffine.Point := by rw [hEq]
  have M : Nat.card ((W'.map (IsLocalRing.residue R)).map
      (iso : IsLocalRing.ResidueField R →+* ZMod p)).toAffine.Point = Nat.card E.toAffine.Point := by
    rw [hmapE]
  refine L.trans ((J.trans T).trans (M.trans ?_))
  rw [card_point_eq_equation_succ E, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 2
  apply Finset.filter_congr
  intro xy _
  simp [E, WeierstrassCurve.Affine.equation_iff]
  try (constructor <;> intro h <;> linear_combination h)

theorem C15_hprime (p : ℕ) [hpF : Fact p.Prime] (hp5 : 5 ≤ p) :
    C15Q.LFunction p = (p : ℤ) -
      ((Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - 15 * xy.1 + 22).card : ℤ) := by
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hpF.out⟩
  have hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hnot : ∀ q : ℕ, q.Prime → q ≠ p → ((q : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
    intro q hq hqp hd
    rw [int_mem_place_iff, hpv] at hd
    exact hqp ((Nat.prime_dvd_prime_iff_eq hpF.out hq).1 (by exact_mod_cast hd)).symm
  have h2 := hnot 2 Nat.prime_two (Ne.symm hp2)
  have h3 := hnot 3 Nat.prime_three (Ne.symm hp3)
  have h := WeierstrassCurve.LFunction_apply_prime_of_good C15Q v (C15_good v h2 h3)
  rw [hpv] at h
  have hc := C15_red_count_ge5 p hp2 hp3
  simp only at hc
  rw [h, hc]
  push_cast
  ring

theorem C15_vals_two (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (C15Q.baseChange (v.adicCompletion ℚ)).Δ
          = exp (-(8 : ℤ)) ∧
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (C15Q.baseChange (v.adicCompletion ℚ)).c₄
          = exp (-(4 : ℤ)) := by
  have h3 : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) 3 = 1 := by
    have := dvr_val_unit v (s := 3) (by rw [hv, Ideal.mem_span_singleton]; rintro ⟨c, hc⟩; have := congrArg Rat.ringOfIntegersEquiv hc; simp only [map_mul, map_ofNat, map_intCast, Int.cast_ofNat] at this; omega)
    simpa using this
  have h5 : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) 5 = 1 := by
    have := dvr_val_unit v (s := 5) (by rw [hv, Ideal.mem_span_singleton]; rintro ⟨c, hc⟩; have := congrArg Rat.ringOfIntegersEquiv hc; simp only [map_mul, map_ofNat, map_intCast, Int.cast_ofNat] at this; omega)
    simpa using this
  have h2 := dvr_val_two v hv
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, WeierstrassCurve.map_c₄, C15Q_Δ,
    C15Q_c₄, map_ofNat]
  constructor
  · rw [show (6912 : v.adicCompletion ℚ) = 2 ^ 8 * 3 ^ 3 by norm_num, map_mul,
      map_pow, map_pow, h2, h3, one_pow, mul_one, ← WithZero.exp_nsmul]
    norm_num
  · rw [show (720 : v.adicCompletion ℚ) = 2 ^ 4 * 3 ^ 2 * 5 by norm_num, map_mul, map_mul,
      map_pow, map_pow, h2, h3, h5, one_pow, mul_one, mul_one, ← WithZero.exp_nsmul]
    norm_num

theorem C15_vals_three (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hv : v.asIdeal = Ideal.span {((3 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (C15Q.baseChange (v.adicCompletion ℚ)).Δ
          = exp (-(3 : ℤ)) ∧
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (C15Q.baseChange (v.adicCompletion ℚ)).c₄
          = exp (-(2 : ℤ)) := by
  have h2 : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) 2 = 1 := by
    have := dvr_val_unit v (s := 2) (by rw [hv, Ideal.mem_span_singleton]; rintro ⟨c, hc⟩; have := congrArg Rat.ringOfIntegersEquiv hc; simp only [map_mul, map_ofNat, map_intCast, Int.cast_ofNat] at this; omega)
    simpa using this
  have h5 : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) 5 = 1 := by
    have := dvr_val_unit v (s := 5) (by rw [hv, Ideal.mem_span_singleton]; rintro ⟨c, hc⟩; have := congrArg Rat.ringOfIntegersEquiv hc; simp only [map_mul, map_ofNat, map_intCast, Int.cast_ofNat] at this; omega)
    simpa using this
  have h3 := dvr_val_three v hv
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, WeierstrassCurve.map_c₄, C15Q_Δ,
    C15Q_c₄, map_ofNat]
  constructor
  · rw [show (6912 : v.adicCompletion ℚ) = 2 ^ 8 * 3 ^ 3 by norm_num, map_mul,
      map_pow, map_pow, h2, h3, one_pow, one_mul, ← WithZero.exp_nsmul]
    norm_num
  · rw [show (720 : v.adicCompletion ℚ) = 2 ^ 4 * 3 ^ 2 * 5 by norm_num, map_mul, map_mul,
      map_pow, map_pow, h2, h3, h5, one_pow, one_mul, mul_one, ← WithZero.exp_nsmul]
    norm_num

theorem C15_local_of_val (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) (n m : ℤ)
    (hn : ¬ (12 : ℤ) ∣ n) (hnm : n ≤ 3 * m)
    (hΔ : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (C15Q.baseChange (v.adicCompletion ℚ)).Δ
          = exp (-n))
    (hc : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (C15Q.baseChange (v.adicCompletion ℚ)).c₄
          = exp (-m)) (k : ℕ) (hk : 1 ≤ k) :
    (C15Q.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ)
      (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ^ k) = 0 := by
  have hm := nm_not_mult_minimal (v.adicCompletionIntegers ℚ) _ n m hnm hΔ hc
  refine WeierstrassCurve.localEulerFactor_ppow_of_additive _ _
    (not_good_minimal_gen _ _ n hn hΔ) hm (fun h => hm h.toHasMultiplicativeReduction) ?_ k hk
  rw [card_residueField_adicCompletionIntegers_rat]
  exact (Rat.HeightOneSpectrum.primesEquiv v).2.one_lt

theorem C15_LFunction_ppow_of_local (p : ℕ) (hp : p.Prime)
    (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p)
    (hloc : ∀ k, 1 ≤ k → (C15Q.baseChange (v.adicCompletion ℚ)).localEulerFactor
      (v.adicCompletionIntegers ℚ)
      (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ^ k) = 0)
    (k : ℕ) (hk : 1 ≤ k) : C15Q.LFunction (p ^ k) = 0 := by
  have hcard := fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) =>
    card_residueField_adicCompletionIntegers_rat w
  have hq : ∀ w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      1 < Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ)) := fun w => by
    rw [hcard w]; exact (Rat.HeightOneSpectrum.primesEquiv w).2.one_lt
  unfold WeierstrassCurve.LFunction
  rw [eulerProduct_apply_ppow_single _ ?hf ?h1 hp v ?ht k]
  · have := hloc k hk
    rwa [hcard v, hpv] at this
  · intro n
    refine WeierstrassCurve.cofinite_trivial_of_card_tendsto
      (fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => (w.adicCompletionIntegers ℚ))
      (fun w => w.adicCompletion ℚ) (fun w => C15Q.baseChange (w.adicCompletion ℚ)) hq ?_ n
    intro m
    have hfin : {q : Nat.Primes | (q : ℕ) ≤ m}.Finite :=
      ((Set.finite_Iic m).preimage (Subtype.val_injective.injOn))
    refine (hfin.preimage (Rat.HeightOneSpectrum.primesEquiv.injective.injOn)).subset ?_
    intro w hw
    simpa [hcard w] using hw
  · intro w
    exact WeierstrassCurve.localEulerFactor_apply_one _ _
  · intro w hw j hj
    apply WeierstrassCurve.localEulerFactor_apply_of_not_pow _ _ (hq w)
    rintro ⟨i, hi⟩
    rw [hcard w] at hi
    have hwp := (Rat.HeightOneSpectrum.primesEquiv w).2
    have hi0 : i ≠ 0 := by
      rintro rfl
      simp at hi
      have := Nat.one_lt_pow (Nat.one_le_iff_ne_zero.mp hj) hp.one_lt
      omega
    have hdvd : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) ∣ p ^ j := hi ▸ dvd_pow_self _ hi0
    have h2 := (Nat.prime_dvd_prime_iff_eq hwp hp).1 (hwp.dvd_of_dvd_pow hdvd)
    exact hw (Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext (h2.trans hpv.symm)))

theorem C15_LFunction_bad (p : ℕ) (hp : p = 2 ∨ p = 3) (k : ℕ) (hk : 1 ≤ k) :
    C15Q.LFunction (p ^ k) = 0 := by
  rcases hp with rfl | rfl
  · set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm
      (⟨2, Nat.prime_two⟩ : Nat.Primes)
    have hp2 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 2 :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)} := by
      rw [place_asIdeal_eq, hp2]; rfl
    exact C15_LFunction_ppow_of_local 2 Nat.prime_two v hp2
      (fun j hj => C15_local_of_val v 8 4 (by decide) (by norm_num) (C15_vals_two v hv).1
        (C15_vals_two v hv).2 j hj) k hk
  · set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm
      (⟨3, Nat.prime_three⟩ : Nat.Primes)
    have hp3 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 3 :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have hv : v.asIdeal = Ideal.span {((3 : ℤ) : NumberField.RingOfIntegers ℚ)} := by
      rw [place_asIdeal_eq, hp3]; rfl
    exact C15_LFunction_ppow_of_local 3 Nat.prime_three v hp3
      (fun j hj => C15_local_of_val v 3 2 (by decide) (by norm_num) (C15_vals_three v hv).1
        (C15_vals_three v hv).2 j hj) k hk

theorem C15_LFunction_rec (p : ℕ) (hp : p.Prime) (k : ℕ) :
    C15Q.LFunction (p ^ (k + 2)) =
      C15Q.LFunction p * C15Q.LFunction (p ^ (k + 1)) -
        (if p = 2 ∨ p = 3 then 0 else (p : ℤ)) * C15Q.LFunction (p ^ k) := by
  by_cases hb : p = 2 ∨ p = 3
  · rw [if_pos hb, C15_LFunction_bad p hb (k + 2) (by omega), C15_LFunction_bad p hb (k + 1) (by omega)]; simp
  · rw [if_neg hb]
    push_neg at hb
    set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm (⟨p, hp⟩ : Nat.Primes)
    have hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have hnot : ∀ q : ℕ, q.Prime → q ≠ p → ((q : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
      intro q hq hqp hd
      rw [int_mem_place_iff, hpv] at hd
      exact hqp ((Nat.prime_dvd_prime_iff_eq hp hq).1 (by exact_mod_cast hd)).symm
    have h2 := hnot 2 Nat.prime_two (Ne.symm hb.1)
    have h3 := hnot 3 Nat.prime_three (Ne.symm hb.2)
    have := WeierstrassCurve.LFunction_rec_of_good C15Q v (C15_good v h2 h3) k
    simpa only [hpv] using this

theorem C15_LFunction_eq (n : ℕ) : C15Q.LFunction n = C36Q.LFunction n := by
  have h := eq_of_recursion (WeierstrassCurve.LFunction_isMultiplicative C15Q)
    (WeierstrassCurve.LFunction_isMultiplicative C36Q)
    (fun p => if p = 2 ∨ p = 3 then 0 else (p : ℤ)) ?_ (fun p hp k => C15_LFunction_rec p hp k)
    (fun p hp k => C36_LFunction_rec C36_LFunction_bad p hp k)
  · rw [h]
  · intro p hp
    haveI := Fact.mk hp
    by_cases hb : p = 2 ∨ p = 3
    · have a := C15_LFunction_bad p hb 1 le_rfl
      have b := C36_LFunction_bad p hb 1 le_rfl
      rw [pow_one] at a b
      rw [a, b]
    · have hp5 : 5 ≤ p := by
        by_contra hlt
        have h2 := hp.two_le
        have : p = 2 ∨ p = 3 ∨ p = 4 := by omega
        rcases this with rfl | rfl | rfl
        · exact hb (Or.inl rfl)
        · exact hb (Or.inr rfl)
        · exact absurd hp (by norm_num)
      rw [C15_hprime p hp5, (c36_hprime_ge5 p hp5).trans (c36_prime p hp5), c15_count_eq p hp5]

/- ---------- C135Q: local data and L-coefficients ---------- -/
theorem C135Q_Δ : C135Q.Δ = 5038848 := by
  simp [C135Q, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]; norm_num

theorem C135Q_c₄ : C135Q.c₄ = 6480 := by
  simp [C135Q, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; norm_num

instance C135_isIntegral (w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :
    WeierstrassCurve.IsIntegral (w.adicCompletionIntegers ℚ) (C135Q.baseChange (w.adicCompletion ℚ)) :=
  ⟨⟨⟨0, 0, 0, -135, -594⟩, by
    ext <;> simp [C135Q, WeierstrassCurve.baseChange, WeierstrassCurve.map] <;> (try norm_cast) <;> (try simp only [map_neg, map_ofNat]) <;> (try rfl)⟩⟩

theorem C135_hm (w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (h2 : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal)
    (h3 : ((3 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal) :
    ((5038848 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal := by
  intro h
  have h' : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 8 * ((3 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 9
      ∈ w.asIdeal := by
    push_cast at h ⊢; norm_num at h ⊢; exact h
  rcases w.isPrime.mem_or_mem h' with a | a
  · exact h2 (w.isPrime.mem_of_pow_mem 8 a)
  · exact h3 (w.isPrime.mem_of_pow_mem 9 a)

theorem C135_good (w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (h2 : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal)
    (h3 : ((3 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal) :
    ((C135Q.baseChange (w.adicCompletion ℚ)).minimal (w.adicCompletionIntegers ℚ)).HasGoodReduction
      (w.adicCompletionIntegers ℚ) := by
  have hm := C135_hm w h2 h3
  have hΔ : HeightOneSpectrum.valuation (w.adicCompletion ℚ)
      (maximalIdeal (w.adicCompletionIntegers ℚ)) (C135Q.baseChange (w.adicCompletion ℚ)).Δ = 1 := by
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, C135Q_Δ]
    simpa using dvr_val_unit w hm
  have hm' := WeierstrassCurve.valuation_Δ_minimal_eq_one _ _ hΔ
  exact WeierstrassCurve.hasGoodReduction_of_valuation_Δ_eq_one _ _ hm'

open WeierstrassCurve IsDedekindDomain in
theorem C135_red_count_ge5 (p : ℕ) [hpF : Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    let w := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hpF.out⟩
    Nat.card (((C135Q.baseChange (w.adicCompletion ℚ)).minimal (w.adicCompletionIntegers ℚ)).reduction
        (w.adicCompletionIntegers ℚ)).toAffine.Point =
      (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - 135 * xy.1 - 594).card + 1 := by
  intro w
  have hpv : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) = p :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hnot : ∀ q : ℕ, q.Prime → q ≠ p → ((q : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal := by
    intro q hq hqp hd
    rw [int_mem_place_iff, hpv] at hd
    exact hqp ((Nat.prime_dvd_prime_iff_eq hpF.out hq).1 (by exact_mod_cast hd)).symm
  have hodd := hnot 2 Nat.prime_two (Ne.symm hp2)
  have h3n := hnot 3 Nat.prime_three (Ne.symm hp3)
  have hgood := C135_good w hodd h3n
  have hm := C135_hm w hodd h3n
  let R := w.adicCompletionIntegers ℚ
  let K := w.adicCompletion ℚ
  let W' : WeierstrassCurve R := ⟨0, 0, 0, -135, -594⟩
  have hEq : W'.baseChange K = C135Q.baseChange K := by
    ext <;> simp [W', C135Q, WeierstrassCurve.baseChange, WeierstrassCurve.map] <;> (try norm_cast) <;> (try simp only [map_neg, map_ofNat]) <;> (try rfl)
  have hcardR : Nat.card (IsLocalRing.ResidueField R) = p := by
    rw [card_residueField_adicCompletionIntegers_rat, hpv]
  haveI : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (by rw [hcardR]; exact hpF.out.ne_zero)
  letI : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
  classical
  have hK : Fintype.card (IsLocalRing.ResidueField R) = p := by rw [← Nat.card_eq_fintype_card, hcardR]
  let iso := ringEquivZModOfCard hK
  let E : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, -135, -594⟩
  have hmapE : (W'.map (IsLocalRing.residue R)).map (iso : IsLocalRing.ResidueField R →+* ZMod p) = E := by
    ext <;> simp [W', E, WeierstrassCurve.map] <;> (try norm_cast) <;> (try simp only [map_neg, map_ofNat]) <;> (try rfl)
  have h64p : (5038848 : ZMod p) ≠ 0 := by
    intro h
    have h0 : ((2 ^ 8 * 3 ^ 9 : ℕ) : ZMod p) = 0 := by
      push_cast; norm_num; exact h
    rw [ZMod.natCast_eq_zero_iff] at h0
    rcases (Nat.Prime.dvd_mul hpF.out).1 h0 with d | d
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hpF.out Nat.prime_two).1 (hpF.out.dvd_of_dvd_pow d))
    · exact hp3 ((Nat.prime_dvd_prime_iff_eq hpF.out Nat.prime_three).1 (hpF.out.dvd_of_dvd_pow d))
  have hEΔ : E.Δ = 5038848 := by simp [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]; norm_num
  haveI hEell : E.IsElliptic := (E.isElliptic_iff).2 (by rw [hEΔ]; exact Ne.isUnit h64p)
  haveI hW'ell : (W'.map (IsLocalRing.residue R)).IsElliptic := by
    refine ((W'.map (IsLocalRing.residue R)).isElliptic_iff).2 (Ne.isUnit ?_)
    intro h0
    have := congrArg (iso : IsLocalRing.ResidueField R →+* ZMod p) h0
    rw [map_zero, ← WeierstrassCurve.map_Δ, hmapE, hEΔ] at this
    exact h64p this
  haveI hmapell : ((W'.map (IsLocalRing.residue R)).map (iso : IsLocalRing.ResidueField R →+* ZMod p)).IsElliptic := by
    rw [hmapE]; exact hEell
  haveI : (((C135Q.baseChange K).minimal R).reduction R).IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction R).1 hgood
  haveI : IsIntegral R (W'.baseChange K) := by rw [hEq]; infer_instance
  haveI : (((W'.baseChange K).minimal R).reduction R).IsElliptic := by
    have := hgood; rw [← hEq] at this; exact (hasGoodReduction_iff_isElliptic_reduction R).1 this
  have hW : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (W'.baseChange K).Δ = 1 := by
    rw [hEq]
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, C135Q_Δ]
    simpa using dvr_val_unit w hm
  have hv2 : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (2 : K) = 1 := by
    simpa using dvr_val_unit w hodd
  have hv3 : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (3 : K) = 1 := by
    simpa using dvr_val_unit w h3n
  have J := card_point_minimal_reduction R W' hW hv2 hv3
  have T := card_point_eq_zmod hK (W'.map (IsLocalRing.residue R))
  have L : Nat.card (((C135Q.baseChange K).minimal R).reduction R).toAffine.Point =
      Nat.card (((W'.baseChange K).minimal R).reduction R).toAffine.Point := by rw [hEq]
  have M : Nat.card ((W'.map (IsLocalRing.residue R)).map
      (iso : IsLocalRing.ResidueField R →+* ZMod p)).toAffine.Point = Nat.card E.toAffine.Point := by
    rw [hmapE]
  refine L.trans ((J.trans T).trans (M.trans ?_))
  rw [card_point_eq_equation_succ E, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 2
  apply Finset.filter_congr
  intro xy _
  simp [E, WeierstrassCurve.Affine.equation_iff]
  try (constructor <;> intro h <;> linear_combination h)

theorem C135_hprime (p : ℕ) [hpF : Fact p.Prime] (hp5 : 5 ≤ p) :
    C135Q.LFunction p = (p : ℤ) -
      ((Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - 135 * xy.1 - 594).card : ℤ) := by
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hpF.out⟩
  have hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hnot : ∀ q : ℕ, q.Prime → q ≠ p → ((q : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
    intro q hq hqp hd
    rw [int_mem_place_iff, hpv] at hd
    exact hqp ((Nat.prime_dvd_prime_iff_eq hpF.out hq).1 (by exact_mod_cast hd)).symm
  have h2 := hnot 2 Nat.prime_two (Ne.symm hp2)
  have h3 := hnot 3 Nat.prime_three (Ne.symm hp3)
  have h := WeierstrassCurve.LFunction_apply_prime_of_good C135Q v (C135_good v h2 h3)
  rw [hpv] at h
  have hc := C135_red_count_ge5 p hp2 hp3
  simp only at hc
  rw [h, hc]
  push_cast
  ring

theorem C135_vals_two (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (C135Q.baseChange (v.adicCompletion ℚ)).Δ
          = exp (-(8 : ℤ)) ∧
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (C135Q.baseChange (v.adicCompletion ℚ)).c₄
          = exp (-(4 : ℤ)) := by
  have h3 : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) 3 = 1 := by
    have := dvr_val_unit v (s := 3) (by rw [hv, Ideal.mem_span_singleton]; rintro ⟨c, hc⟩; have := congrArg Rat.ringOfIntegersEquiv hc; simp only [map_mul, map_ofNat, map_intCast, Int.cast_ofNat] at this; omega)
    simpa using this
  have h5 : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) 5 = 1 := by
    have := dvr_val_unit v (s := 5) (by rw [hv, Ideal.mem_span_singleton]; rintro ⟨c, hc⟩; have := congrArg Rat.ringOfIntegersEquiv hc; simp only [map_mul, map_ofNat, map_intCast, Int.cast_ofNat] at this; omega)
    simpa using this
  have h2 := dvr_val_two v hv
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, WeierstrassCurve.map_c₄, C135Q_Δ,
    C135Q_c₄, map_ofNat]
  constructor
  · rw [show (5038848 : v.adicCompletion ℚ) = 2 ^ 8 * 3 ^ 9 by norm_num, map_mul,
      map_pow, map_pow, h2, h3, one_pow, mul_one, ← WithZero.exp_nsmul]
    norm_num
  · rw [show (6480 : v.adicCompletion ℚ) = 2 ^ 4 * 3 ^ 4 * 5 by norm_num, map_mul, map_mul,
      map_pow, map_pow, h2, h3, h5, one_pow, mul_one, mul_one, ← WithZero.exp_nsmul]
    norm_num

theorem C135_vals_three (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hv : v.asIdeal = Ideal.span {((3 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (C135Q.baseChange (v.adicCompletion ℚ)).Δ
          = exp (-(9 : ℤ)) ∧
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (C135Q.baseChange (v.adicCompletion ℚ)).c₄
          = exp (-(4 : ℤ)) := by
  have h2 : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) 2 = 1 := by
    have := dvr_val_unit v (s := 2) (by rw [hv, Ideal.mem_span_singleton]; rintro ⟨c, hc⟩; have := congrArg Rat.ringOfIntegersEquiv hc; simp only [map_mul, map_ofNat, map_intCast, Int.cast_ofNat] at this; omega)
    simpa using this
  have h5 : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) 5 = 1 := by
    have := dvr_val_unit v (s := 5) (by rw [hv, Ideal.mem_span_singleton]; rintro ⟨c, hc⟩; have := congrArg Rat.ringOfIntegersEquiv hc; simp only [map_mul, map_ofNat, map_intCast, Int.cast_ofNat] at this; omega)
    simpa using this
  have h3 := dvr_val_three v hv
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, WeierstrassCurve.map_c₄, C135Q_Δ,
    C135Q_c₄, map_ofNat]
  constructor
  · rw [show (5038848 : v.adicCompletion ℚ) = 2 ^ 8 * 3 ^ 9 by norm_num, map_mul,
      map_pow, map_pow, h2, h3, one_pow, one_mul, ← WithZero.exp_nsmul]
    norm_num
  · rw [show (6480 : v.adicCompletion ℚ) = 2 ^ 4 * 3 ^ 4 * 5 by norm_num, map_mul, map_mul,
      map_pow, map_pow, h2, h3, h5, one_pow, one_mul, mul_one, ← WithZero.exp_nsmul]
    norm_num

theorem C135_local_of_val (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) (n m : ℤ)
    (hn : ¬ (12 : ℤ) ∣ n) (hnm : n ≤ 3 * m)
    (hΔ : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (C135Q.baseChange (v.adicCompletion ℚ)).Δ
          = exp (-n))
    (hc : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (C135Q.baseChange (v.adicCompletion ℚ)).c₄
          = exp (-m)) (k : ℕ) (hk : 1 ≤ k) :
    (C135Q.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ)
      (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ^ k) = 0 := by
  have hm := nm_not_mult_minimal (v.adicCompletionIntegers ℚ) _ n m hnm hΔ hc
  refine WeierstrassCurve.localEulerFactor_ppow_of_additive _ _
    (not_good_minimal_gen _ _ n hn hΔ) hm (fun h => hm h.toHasMultiplicativeReduction) ?_ k hk
  rw [card_residueField_adicCompletionIntegers_rat]
  exact (Rat.HeightOneSpectrum.primesEquiv v).2.one_lt

theorem C135_LFunction_ppow_of_local (p : ℕ) (hp : p.Prime)
    (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p)
    (hloc : ∀ k, 1 ≤ k → (C135Q.baseChange (v.adicCompletion ℚ)).localEulerFactor
      (v.adicCompletionIntegers ℚ)
      (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ^ k) = 0)
    (k : ℕ) (hk : 1 ≤ k) : C135Q.LFunction (p ^ k) = 0 := by
  have hcard := fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) =>
    card_residueField_adicCompletionIntegers_rat w
  have hq : ∀ w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      1 < Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ)) := fun w => by
    rw [hcard w]; exact (Rat.HeightOneSpectrum.primesEquiv w).2.one_lt
  unfold WeierstrassCurve.LFunction
  rw [eulerProduct_apply_ppow_single _ ?hf ?h1 hp v ?ht k]
  · have := hloc k hk
    rwa [hcard v, hpv] at this
  · intro n
    refine WeierstrassCurve.cofinite_trivial_of_card_tendsto
      (fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => (w.adicCompletionIntegers ℚ))
      (fun w => w.adicCompletion ℚ) (fun w => C135Q.baseChange (w.adicCompletion ℚ)) hq ?_ n
    intro m
    have hfin : {q : Nat.Primes | (q : ℕ) ≤ m}.Finite :=
      ((Set.finite_Iic m).preimage (Subtype.val_injective.injOn))
    refine (hfin.preimage (Rat.HeightOneSpectrum.primesEquiv.injective.injOn)).subset ?_
    intro w hw
    simpa [hcard w] using hw
  · intro w
    exact WeierstrassCurve.localEulerFactor_apply_one _ _
  · intro w hw j hj
    apply WeierstrassCurve.localEulerFactor_apply_of_not_pow _ _ (hq w)
    rintro ⟨i, hi⟩
    rw [hcard w] at hi
    have hwp := (Rat.HeightOneSpectrum.primesEquiv w).2
    have hi0 : i ≠ 0 := by
      rintro rfl
      simp at hi
      have := Nat.one_lt_pow (Nat.one_le_iff_ne_zero.mp hj) hp.one_lt
      omega
    have hdvd : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) ∣ p ^ j := hi ▸ dvd_pow_self _ hi0
    have h2 := (Nat.prime_dvd_prime_iff_eq hwp hp).1 (hwp.dvd_of_dvd_pow hdvd)
    exact hw (Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext (h2.trans hpv.symm)))

theorem C135_LFunction_bad (p : ℕ) (hp : p = 2 ∨ p = 3) (k : ℕ) (hk : 1 ≤ k) :
    C135Q.LFunction (p ^ k) = 0 := by
  rcases hp with rfl | rfl
  · set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm
      (⟨2, Nat.prime_two⟩ : Nat.Primes)
    have hp2 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 2 :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)} := by
      rw [place_asIdeal_eq, hp2]; rfl
    exact C135_LFunction_ppow_of_local 2 Nat.prime_two v hp2
      (fun j hj => C135_local_of_val v 8 4 (by decide) (by norm_num) (C135_vals_two v hv).1
        (C135_vals_two v hv).2 j hj) k hk
  · set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm
      (⟨3, Nat.prime_three⟩ : Nat.Primes)
    have hp3 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 3 :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have hv : v.asIdeal = Ideal.span {((3 : ℤ) : NumberField.RingOfIntegers ℚ)} := by
      rw [place_asIdeal_eq, hp3]; rfl
    exact C135_LFunction_ppow_of_local 3 Nat.prime_three v hp3
      (fun j hj => C135_local_of_val v 9 4 (by decide) (by norm_num) (C135_vals_three v hv).1
        (C135_vals_three v hv).2 j hj) k hk

theorem C135_LFunction_rec (p : ℕ) (hp : p.Prime) (k : ℕ) :
    C135Q.LFunction (p ^ (k + 2)) =
      C135Q.LFunction p * C135Q.LFunction (p ^ (k + 1)) -
        (if p = 2 ∨ p = 3 then 0 else (p : ℤ)) * C135Q.LFunction (p ^ k) := by
  by_cases hb : p = 2 ∨ p = 3
  · rw [if_pos hb, C135_LFunction_bad p hb (k + 2) (by omega), C135_LFunction_bad p hb (k + 1) (by omega)]; simp
  · rw [if_neg hb]
    push_neg at hb
    set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm (⟨p, hp⟩ : Nat.Primes)
    have hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have hnot : ∀ q : ℕ, q.Prime → q ≠ p → ((q : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
      intro q hq hqp hd
      rw [int_mem_place_iff, hpv] at hd
      exact hqp ((Nat.prime_dvd_prime_iff_eq hp hq).1 (by exact_mod_cast hd)).symm
    have h2 := hnot 2 Nat.prime_two (Ne.symm hb.1)
    have h3 := hnot 3 Nat.prime_three (Ne.symm hb.2)
    have := WeierstrassCurve.LFunction_rec_of_good C135Q v (C135_good v h2 h3) k
    simpa only [hpv] using this

theorem C135_LFunction_eq (n : ℕ) : C135Q.LFunction n = C36Q.LFunction n := by
  have h := eq_of_recursion (WeierstrassCurve.LFunction_isMultiplicative C135Q)
    (WeierstrassCurve.LFunction_isMultiplicative C36Q)
    (fun p => if p = 2 ∨ p = 3 then 0 else (p : ℤ)) ?_ (fun p hp k => C135_LFunction_rec p hp k)
    (fun p hp k => C36_LFunction_rec C36_LFunction_bad p hp k)
  · rw [h]
  · intro p hp
    haveI := Fact.mk hp
    by_cases hb : p = 2 ∨ p = 3
    · have a := C135_LFunction_bad p hb 1 le_rfl
      have b := C36_LFunction_bad p hb 1 le_rfl
      rw [pow_one] at a b
      rw [a, b]
    · have hp5 : 5 ≤ p := by
        by_contra hlt
        have h2 := hp.two_le
        have : p = 2 ∨ p = 3 ∨ p = 4 := by omega
        rcases this with rfl | rfl | rfl
        · exact hb (Or.inl rfl)
        · exact hb (Or.inr rfl)
        · exact absurd hp (by norm_num)
      rw [C135_hprime p hp5, (c36_hprime_ge5 p hp5).trans (c36_prime p hp5), c135_count_eq p hp5]

#print axioms C15R.rank_zero
#print axioms C135R.rank_zero
#print axioms C15_LFunction_eq
#print axioms C135_LFunction_eq
