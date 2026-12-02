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

#print axioms C27R.rank_zero
