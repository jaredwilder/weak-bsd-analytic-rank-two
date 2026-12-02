import Mathlib

open WeierstrassCurve WeierstrassCurve.Affine

namespace E9D

theorem sqc {a b c : ℤ} (h : IsCoprime a b) (e : a * b = c ^ 2) : ∃ a0, a = a0 ^ 2 ∨ a = -a0 ^ 2 :=
  Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp h) e

theorem not_both3 {a b : ℤ} (h : IsCoprime a b) (ha : (3:ℤ) ∣ a) (hb : (3:ℤ) ∣ b) : False := by
  have := Int.isUnit_iff.mp (h.isUnit_of_dvd' ha hb)
  omega

theorem sq_eq_sq_nonneg {a b : ℤ} (h : (a ^ 2) ^ 2 = (b ^ 2) ^ 2) : a ^ 2 = b ^ 2 := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
  · exact h
  · nlinarith [sq_nonneg a, sq_nonneg b]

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

theorem H4pos {a b f : ℤ} (hc : IsCoprime a b) (hf : f ≠ 0) (ha : 0 < a) (h : a * b = f ^ 4) :
    ∃ r s, IsCoprime r s ∧ f ^ 2 = r ^ 2 * s ^ 2 ∧ a = r ^ 4 ∧ b = s ^ 4 := by
  obtain ⟨r, s, hrs, hf2, hh⟩ := H4 hc hf h
  rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨r, s, hrs, hf2, h1, h2⟩
  · exfalso
    have : 0 ≤ r ^ 4 := by positivity
    linarith

theorem pull {u v c f : ℤ} (p : ℤ) (hp : Prime p) (hc : IsCoprime u v) (h : u * v = p ^ 2 * c * f) :
    (∃ u', u = p ^ 2 * u' ∧ u' * v = c * f) ∨ (∃ v', v = p ^ 2 * v' ∧ u * v' = c * f) := by
  have hd : p ∣ u * v := ⟨p * c * f, by rw [h]; ring⟩
  rcases hp.dvd_or_dvd hd with ⟨u1, rfl⟩ | ⟨v1, rfl⟩
  · have hpv : ¬ p ∣ v := fun hv => hp.not_unit (hc.isUnit_of_dvd' (dvd_mul_right p u1) hv)
    have h1 : u1 * v = p * (c * f) := by
      apply mul_left_cancel₀ hp.ne_zero; linear_combination h
    rcases hp.dvd_or_dvd (⟨c * f, h1⟩ : p ∣ u1 * v) with ⟨u2, rfl⟩ | hv
    · left; refine ⟨u2, by ring, ?_⟩
      apply mul_left_cancel₀ hp.ne_zero; linear_combination h1
    · exact absurd hv hpv
  · have hpu : ¬ p ∣ u := fun hu => hp.not_unit (hc.isUnit_of_dvd' hu (dvd_mul_right p v1))
    have h1 : u * v1 = p * (c * f) := by
      apply mul_left_cancel₀ hp.ne_zero; linear_combination h
    rcases hp.dvd_or_dvd (⟨c * f, h1⟩ : p ∣ u * v1) with hu | ⟨v2, rfl⟩
    · exact absurd hu hpu
    · right; refine ⟨v2, by ring, ?_⟩
      apply mul_left_cancel₀ hp.ne_zero; linear_combination h1

theorem H9 {u v E : ℤ} (hc : IsCoprime u v) (hE : E ≠ 0) (hu : 0 < u) (hv : 0 < v)
    (h : u * v = 9 * E ^ 4) :
    ∃ a b, IsCoprime a b ∧ E ^ 2 = a ^ 2 * b ^ 2 ∧
      ((u = 9 * a ^ 4 ∧ v = b ^ 4) ∨ (u = a ^ 4 ∧ v = 9 * b ^ 4)) := by
  rcases pull 3 Int.prime_three hc (c := 1) (f := E ^ 4) (by rw [h]; ring) with
    ⟨u', rfl, h'⟩ | ⟨v', rfl, h'⟩
  · have hu' : 0 < u' := by linarith [show (3:ℤ) ^ 2 * u' = 9 * u' by ring]
    obtain ⟨a, b, hab, hE2, h1, h2⟩ := H4pos hc.of_mul_left_right hE hu' (by rw [h']; ring)
    exact ⟨a, b, hab, hE2, Or.inl ⟨by rw [h1]; ring, h2⟩⟩
  · obtain ⟨a, b, hab, hE2, h1, h2⟩ := H4pos hc.of_mul_right_right hE hu (by rw [h']; ring)
    exact ⟨a, b, hab, hE2, Or.inr ⟨h1, by rw [h2]; ring⟩⟩

theorem H36 {u v f : ℤ} (hc : IsCoprime u v) (hf : f ≠ 0) (hu : 0 < u) (hv : 0 < v)
    (h : u * v = 36 * f ^ 4) :
    ∃ a b, IsCoprime a b ∧ f ^ 2 = a ^ 2 * b ^ 2 ∧
      ((u = a ^ 4 ∧ v = 36 * b ^ 4) ∨ (u = 4 * a ^ 4 ∧ v = 9 * b ^ 4) ∨
       (u = 9 * a ^ 4 ∧ v = 4 * b ^ 4) ∨ (u = 36 * a ^ 4 ∧ v = b ^ 4)) := by
  rcases pull 2 Int.prime_two hc (c := 9) (f := f ^ 4) (by rw [h]; ring) with
    ⟨u1, rfl, h1⟩ | ⟨v1, rfl, h1⟩
  · have hc1 : IsCoprime u1 v := hc.of_mul_left_right
    have hu1 : 0 < u1 := by linarith [show (2:ℤ) ^ 2 * u1 = 4 * u1 by ring]
    rcases pull 3 Int.prime_three hc1 (c := 1) (f := f ^ 4) (by rw [h1]; ring) with
      ⟨u2, rfl, h2⟩ | ⟨v2, rfl, h2⟩
    · have hu2 : 0 < u2 := by linarith [show (3:ℤ) ^ 2 * u2 = 9 * u2 by ring]
      obtain ⟨a, b, hab, hf2, e1, e2⟩ := H4pos hc1.of_mul_left_right hf hu2 (by rw [h2]; ring)
      exact ⟨a, b, hab, hf2, Or.inr (Or.inr (Or.inr ⟨by rw [e1]; ring, e2⟩))⟩
    · obtain ⟨a, b, hab, hf2, e1, e2⟩ := H4pos hc1.of_mul_right_right hf hu1 (by rw [h2]; ring)
      exact ⟨a, b, hab, hf2, Or.inr (Or.inl ⟨by rw [e1]; ring, by rw [e2]; ring⟩)⟩
  · have hc1 : IsCoprime u v1 := hc.of_mul_right_right
    rcases pull 3 Int.prime_three hc1 (c := 1) (f := f ^ 4) (by rw [h1]; ring) with
      ⟨u2, rfl, h2⟩ | ⟨v2, rfl, h2⟩
    · have hu2 : 0 < u2 := by linarith [show (3:ℤ) ^ 2 * u2 = 9 * u2 by ring]
      obtain ⟨a, b, hab, hf2, e1, e2⟩ := H4pos hc1.of_mul_left_right hf hu2 (by rw [h2]; ring)
      exact ⟨a, b, hab, hf2, Or.inr (Or.inr (Or.inl ⟨by rw [e1]; ring, by rw [e2]; ring⟩))⟩
    · obtain ⟨a, b, hab, hf2, e1, e2⟩ := H4pos hc1.of_mul_right_right hf hu (by rw [h2]; ring)
      exact ⟨a, b, hab, hf2, Or.inl ⟨e1, by rw [e2]; ring⟩⟩

theorem dvd3 {a : ℤ} (h : (a : ZMod 3) = 0) : (3:ℤ) ∣ a := by
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).1 h
  exact_mod_cast this

theorem z3 : ∀ x y z : ZMod 3, x ^ 2 = 9 * z ^ 4 - y ^ 4 → x = 0 ∧ y = 0 := by decide

theorem p16a : ∀ k : ZMod 16, (2 * k) ^ 4 = 0 := by decide
theorem p16b : ∀ k : ZMod 16, (2 * k + 1) ^ 4 = 1 := by decide
theorem p16c : ∀ c : ZMod 16, c ^ 2 ≠ 7 ∧ c ^ 2 ≠ 8 := by decide

theorem pos_pair {u v : ℤ} (hs : 0 < u + v) (hp : 0 < u * v) : 0 < u ∧ 0 < v := by
  constructor
  · by_contra hu; push_neg at hu; nlinarith [sq_nonneg u]
  · by_contra hv; push_neg at hv; nlinarith [sq_nonneg v]

theorem r1_not3 {m e n : ℤ} (hme : IsCoprime m e) (h : n ^ 2 = m ^ 4 - 9 * e ^ 4) :
    ¬ (3:ℤ) ∣ m := by
  rintro ⟨m', rfl⟩
  have h3n : (3:ℤ) ∣ n :=
    Int.prime_three.dvd_of_dvd_pow (n := 2) ⟨27 * m' ^ 4 - 3 * e ^ 4, by rw [h]; ring⟩
  obtain ⟨n', rfl⟩ := h3n
  have h2 : n' ^ 2 = 9 * m' ^ 4 - e ^ 4 := by
    have : 9 * n' ^ 2 = 9 * (9 * m' ^ 4 - e ^ 4) := by linear_combination h
    exact mul_left_cancel₀ (by norm_num) this
  have hz := congrArg (Int.cast : ℤ → ZMod 3) h2
  push_cast at hz
  exact not_both3 hme (dvd_mul_right 3 m') (dvd3 (z3 _ _ _ hz).2)

theorem r1_even {m e n : ℤ} (hme : IsCoprime m e) (h : n ^ 2 = m ^ 4 - 9 * e ^ 4) :
    (∃ f, e = 2 * f) ∧ ¬ (2:ℤ) ∣ m := by
  rcases Int.even_or_odd' e with ⟨k, rfl | rfl⟩
  · refine ⟨⟨k, rfl⟩, ?_⟩
    rintro ⟨j, rfl⟩
    have := Int.isUnit_iff.mp (hme.isUnit_of_dvd' (dvd_mul_right 2 j) (dvd_mul_right 2 k))
    omega
  · exfalso
    have hz := congrArg (Int.cast : ℤ → ZMod 16) h
    push_cast at hz
    rw [p16b] at hz
    rcases Int.even_or_odd' m with ⟨j, rfl | rfl⟩
    · push_cast at hz
      rw [p16a] at hz
      exact (p16c n).1 (by rw [hz]; decide)
    · push_cast at hz
      rw [p16b] at hz
      exact (p16c n).2 (by rw [hz]; decide)

theorem r1_step {m e n : ℤ} (hme : IsCoprime m e) (he : e ≠ 0) (h : n ^ 2 = m ^ 4 - 9 * e ^ 4) :
    ∃ M E q : ℤ, IsCoprime M E ∧ M ≠ 0 ∧ E ≠ 0 ∧ q ^ 2 = M ^ 4 + 36 * E ^ 4 ∧
      (M * E) ^ 2 ≤ e ^ 2 := by
  have hm3 := r1_not3 hme h
  obtain ⟨⟨f, rfl⟩, hm2⟩ := r1_even hme h
  have hf : f ≠ 0 := by rintro rfl; simp at he
  have hm0 : m ≠ 0 := by rintro rfl; exact hm2 (dvd_zero 2)
  have hz := congrArg (Int.cast : ℤ → ZMod 2) h
  push_cast at hz
  have key : ∀ a b c : ZMod 2, c ^ 2 = a ^ 4 - 9 * (2 * b) ^ 4 → c = a ^ 2 := by decide
  have h2 : ((n : ℤ) : ZMod 2) = ((m ^ 2 : ℤ) : ZMod 2) := by
    push_cast; exact key _ _ _ hz
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).1 h2
  have e1 : 2 * k = m ^ 2 - n := by push_cast at hk; linarith
  have hp4 : 4 * (k * (k + n)) = 4 * (36 * f ^ 4) := by
    linear_combination (2 * k + n + m ^ 2) * e1 - h
  have huv : k * (k + n) = 36 * f ^ 4 := mul_left_cancel₀ (by norm_num) hp4
  have hsum : k + (k + n) = m ^ 2 := by linarith
  have hf4 : 0 < f ^ 4 := by positivity
  have hm2p : 0 < m ^ 2 := by positivity
  obtain ⟨hu, hv⟩ := pos_pair (u := k) (v := k + n) (by linarith) (by rw [huv]; positivity)
  have h2c : IsCoprime (2:ℤ) m := (Int.prime_two.irreducible.coprime_iff_not_dvd).2 hm2
  have h3c : IsCoprime (3:ℤ) m := (Int.prime_three.irreducible.coprime_iff_not_dvd).2 hm3
  have h36c : IsCoprime (36:ℤ) m := by
    have := (h2c.pow_left (m := 2)).mul_left (h3c.pow_left (m := 2))
    have e36 : (2:ℤ) ^ 2 * 3 ^ 2 = 36 := by norm_num
    rw [e36] at this; exact this
  have hcop : IsCoprime k (k + n) := by
    apply isCoprime_of_prime_dvd
    · rintro ⟨h0, _⟩; linarith
    · intro p hp hpu hpv
      have hpm : p ∣ m := hp.dvd_of_dvd_pow (n := 2) (hsum ▸ dvd_add hpu hpv)
      have hp36 : p ∣ 36 * f ^ 4 := huv ▸ dvd_mul_of_dvd_left hpu (k + n)
      rcases hp.dvd_or_dvd hp36 with h36 | hf4'
      · exact hp.not_unit (h36c.isUnit_of_dvd' h36 hpm)
      · exact hp.not_unit (hme.isUnit_of_dvd' hpm
          (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hf4') 2))
  obtain ⟨a, b, hab, hf2, hc⟩ := H36 hcop hf hu hv huv
  have ha0 : a ≠ 0 := by rintro rfl; apply hf; simpa using hf2
  have hb0 : b ≠ 0 := by rintro rfl; apply hf; simpa using hf2
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨a, b, m, hab, ha0, hb0, by linear_combination h1 + h2 - hsum, ?_⟩
    rw [mul_pow, ← hf2]; nlinarith [sq_nonneg f]
  · have hcc := hcop
    rw [h2, h1] at hcc
    have h2b : IsCoprime (2:ℤ) b :=
      (hcc.of_isCoprime_of_dvd_left ⟨2 * a ^ 4, by ring⟩).of_isCoprime_of_dvd_right ⟨9 * b ^ 3, by ring⟩
    refine ⟨2 * a, b, 2 * m, h2b.mul_left hab, by positivity, hb0,
      by linear_combination 4 * (h1 + h2 - hsum), (by linear_combination (-4) * hf2 : _ = _).le⟩
  · have hcc := hcop
    rw [h2, h1] at hcc
    have h2a : IsCoprime (2:ℤ) a :=
      (hcc.symm.of_isCoprime_of_dvd_left ⟨2 * b ^ 4, by ring⟩).of_isCoprime_of_dvd_right ⟨9 * a ^ 3, by ring⟩
    refine ⟨2 * b, a, 2 * m, h2a.mul_left hab.symm, by positivity, ha0,
      by linear_combination 4 * (h1 + h2 - hsum), (by linear_combination (-4) * hf2 : _ = _).le⟩
  · refine ⟨b, a, m, hab.symm, hb0, ha0, by linear_combination h1 + h2 - hsum, ?_⟩
    rw [mul_pow, mul_comm, ← hf2]; nlinarith [sq_nonneg f]

theorem r2_step {M E q : ℤ} (hME : IsCoprime M E) (hE : E ≠ 0) (h3 : ¬ (3:ℤ) ∣ M)
    (h : q ^ 2 = M ^ 4 + 36 * E ^ 4) :
    ∃ b a, IsCoprime b a ∧ a ≠ 0 ∧ E ^ 2 = a ^ 2 * b ^ 2 ∧ M ^ 2 = b ^ 4 - 9 * a ^ 4 := by
  obtain ⟨q, hq0, h⟩ : ∃ q' : ℤ, 0 ≤ q' ∧ q' ^ 2 = M ^ 4 + 36 * E ^ 4 :=
    ⟨|q|, abs_nonneg q, by rw [sq_abs]; exact h⟩
  have hE4 : 0 < E ^ 4 := by positivity
  have hM4 : 0 ≤ M ^ 4 := by positivity
  have hq : 0 < q := by
    refine lt_of_le_of_ne hq0 ?_
    intro h0; subst h0
    linarith [show (0:ℤ) ^ 2 = 0 by norm_num]
  have hz := congrArg (Int.cast : ℤ → ZMod 2) h
  push_cast at hz
  have key : ∀ a b c : ZMod 2, c ^ 2 = a ^ 4 + 36 * b ^ 4 → c = a ^ 2 := by decide
  have h2 : ((M ^ 2 : ℤ) : ZMod 2) = ((q : ℤ) : ZMod 2) := by
    push_cast; exact (key _ _ _ hz).symm
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).1 h2
  have e1 : 2 * k = q - M ^ 2 := by push_cast at hk; linarith
  have hp4 : 4 * (k * (k + M ^ 2)) = 4 * (9 * E ^ 4) := by
    linear_combination (2 * k + M ^ 2 + q) * e1 + h
  have huv : k * (k + M ^ 2) = 9 * E ^ 4 := mul_left_cancel₀ (by norm_num) hp4
  obtain ⟨hu, hv⟩ := pos_pair (u := k) (v := k + M ^ 2) (by linarith) (by rw [huv]; positivity)
  have h9c : IsCoprime (9:ℤ) M := by
    have := ((Int.prime_three.irreducible.coprime_iff_not_dvd).2 h3).pow_left (m := 2)
    have e9 : (3:ℤ) ^ 2 = 9 := by norm_num
    rw [e9] at this; exact this
  have hcop : IsCoprime k (k + M ^ 2) := by
    apply isCoprime_of_prime_dvd
    · rintro ⟨h0, _⟩; linarith
    · intro p hp hpu hpv
      have hpM : p ∣ M := hp.dvd_of_dvd_pow (n := 2) (by simpa using dvd_sub hpv hpu)
      have hp9 : p ∣ 9 * E ^ 4 := huv ▸ dvd_mul_of_dvd_left hpu (k + M ^ 2)
      rcases hp.dvd_or_dvd hp9 with h9 | hE4'
      · exact hp.not_unit (h9c.isUnit_of_dvd' h9 hpM)
      · exact hp.not_unit (hME.isUnit_of_dvd' hpM (hp.dvd_of_dvd_pow hE4'))
  obtain ⟨a, b, hab, hE2, hc⟩ := H9 hcop hE hu hv huv
  have ha0 : a ≠ 0 := by rintro rfl; apply hE; simpa using hE2
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨b, a, hab.symm, ha0, hE2, by linear_combination h2 - h1⟩
  · exfalso
    have hM' : M ^ 2 = 9 * b ^ 4 - a ^ 4 := by linear_combination h2 - h1
    have hz3 := congrArg (Int.cast : ℤ → ZMod 3) hM'
    push_cast at hz3
    exact h3 (dvd3 (z3 _ _ _ hz3).1)

theorem r2_none : ∀ K : ℕ, ∀ M E q : ℤ, (M * E).natAbs = K → M ≠ 0 → E ≠ 0 → IsCoprime M E →
    q ^ 2 = M ^ 4 + 36 * E ^ 4 → False := by
  intro K
  induction K using Nat.strong_induction_on with
  | _ K ih =>
  intro M E q hK hM hE hME h
  have hlt : ∀ M' E' q' : ℤ, (M' * E') ^ 2 < (M * E) ^ 2 → M' ≠ 0 → E' ≠ 0 → IsCoprime M' E' →
      q' ^ 2 = M' ^ 4 + 36 * E' ^ 4 → False := by
    intro M' E' q' hl h1 h2 h3 h4
    exact ih _ (by rw [← hK]; exact Int.natAbs_lt_iff_sq_lt.2 hl) M' E' q' rfl h1 h2 h3 h4
  by_cases h3 : (3:ℤ) ∣ M
  · obtain ⟨M1, rfl⟩ := h3
    have hq3 : (3:ℤ) ∣ q :=
      Int.prime_three.dvd_of_dvd_pow (n := 2) ⟨27 * M1 ^ 4 + 12 * E ^ 4, by rw [h]; ring⟩
    obtain ⟨q1, rfl⟩ := hq3
    have h1 : q1 ^ 2 = 9 * M1 ^ 4 + 4 * E ^ 4 := by
      have : 9 * q1 ^ 2 = 9 * (9 * M1 ^ 4 + 4 * E ^ 4) := by linear_combination h
      exact mul_left_cancel₀ (by norm_num) this
    rcases Int.even_or_odd' M1 with ⟨j, rfl | rfl⟩
    · have hq2 : (2:ℤ) ∣ q1 :=
        Int.prime_two.dvd_of_dvd_pow (n := 2) ⟨72 * j ^ 4 + 2 * E ^ 4, by rw [h1]; ring⟩
      obtain ⟨q2, rfl⟩ := hq2
      have h2 : q2 ^ 2 = E ^ 4 + 36 * j ^ 4 := by
        have : 4 * q2 ^ 2 = 4 * (E ^ 4 + 36 * j ^ 4) := by linear_combination h1
        exact mul_left_cancel₀ (by norm_num) this
      have hj0 : j ≠ 0 := by rintro rfl; simp at hM
      have hcop : IsCoprime E j := hME.symm.of_mul_right_right.of_mul_right_right
      have hpos : 0 < (E * j) ^ 2 := by positivity
      apply hlt E j q2 _ hE hj0 hcop h2
      have e : (3 * (2 * j) * E) ^ 2 = 36 * (E * j) ^ 2 := by ring
      rw [e]; linarith
    · have hj0 : 2 * j + 1 ≠ 0 := by omega
      have h2j : IsCoprime (2:ℤ) (2 * j + 1) := ⟨-j, 1, by ring⟩
      have hcop : IsCoprime (2 * E) (2 * j + 1) := h2j.mul_left hME.symm.of_mul_right_right
      have hpos : 0 < (E * (2 * j + 1)) ^ 2 := by positivity
      apply hlt (2 * E) (2 * j + 1) (2 * q1) _ (by positivity) hj0 hcop
        (by linear_combination 4 * h1)
      have e1 : (2 * E * (2 * j + 1)) ^ 2 = 4 * (E * (2 * j + 1)) ^ 2 := by ring
      have e2 : (3 * (2 * j + 1) * E) ^ 2 = 9 * (E * (2 * j + 1)) ^ 2 := by ring
      rw [e1, e2]; linarith
  · obtain ⟨b, a, hab, ha0, hE2, hR1⟩ := r2_step hME hE h3 h
    obtain ⟨M2, E2, q2, hc2, hM2, hE2', hq2, hbd⟩ := r1_step hab ha0 hR1
    apply hlt M2 E2 q2 _ hM2 hE2' hc2 hq2
    have ha1 : 1 ≤ a ^ 2 := (by positivity : 0 < a ^ 2)
    have hb0 : b ≠ 0 := by rintro rfl; apply hE; simpa using hE2
    have hb2 : 2 ≤ b ^ 2 := by
      by_contra hc
      push_neg at hc
      have hb1 : b ^ 2 ≤ 1 := by linarith
      have hb4 : b ^ 4 ≤ 1 := by nlinarith [sq_nonneg b]
      have ha4 : 1 ≤ a ^ 4 := by nlinarith
      nlinarith [sq_nonneg M]
    have s1 : a ^ 2 < E ^ 2 := by rw [hE2]; nlinarith
    have hM1 : 1 ≤ M ^ 2 := (by positivity : 0 < M ^ 2)
    have s2 : E ^ 2 ≤ (M * E) ^ 2 := by rw [mul_pow]; nlinarith [sq_nonneg E]
    linarith

theorem r2_rat (s r : ℚ) (hs : s ≠ 0) (h : s ^ 4 + 36 = r ^ 2) : False := by
  set M : ℤ := s.num with hMdef
  set E : ℤ := (s.den : ℤ) with hEdef
  have hE0 : E ≠ 0 := by simp [E]
  have hM0 : M ≠ 0 := by simpa [M] using hs
  have hsE : s * (E : ℚ) = (M : ℚ) := by
    simp only [E, M]; push_cast; exact Rat.mul_den_eq_num s
  have hkey : (r * (E : ℚ) ^ 2) ^ 2 = (s * E) ^ 4 + 36 * (E : ℚ) ^ 4 := by
    linear_combination (-(E : ℚ) ^ 4) * h
  rw [hsE] at hkey
  have hden : (r * (E : ℚ) ^ 2).den = 1 := by
    have h1 : ((r * (E : ℚ) ^ 2) ^ 2).den = 1 := by
      have hc : (((M ^ 4 + 36 * E ^ 4 : ℤ)) : ℚ) = (M : ℚ) ^ 4 + 36 * (E : ℚ) ^ 4 := by
        push_cast; ring
      rw [hkey, ← hc]; exact Rat.den_intCast _
    rw [Rat.den_pow] at h1
    rcases Nat.pow_eq_one.1 h1 with h2 | h2
    · exact h2
    · norm_num at h2
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (n : ℚ) = r * (E : ℚ) ^ 2 :=
    ⟨(r * (E : ℚ) ^ 2).num, (Rat.den_eq_one_iff _).1 hden⟩
  have hint : n ^ 2 = M ^ 4 + 36 * E ^ 4 := by
    have : ((n ^ 2 : ℤ) : ℚ) = ((M ^ 4 + 36 * E ^ 4 : ℤ) : ℚ) := by
      push_cast; rw [hn, hkey]
    exact_mod_cast this
  have hcop : IsCoprime M E := Int.isCoprime_iff_gcd_eq_one.mpr s.reduced
  exact r2_none _ M E n rfl hM0 hE0 hcop hint

end E9D

namespace E9

theorem E9_rat_x (x y : ℚ) (h : y ^ 2 = x ^ 3 - 9 * x) : x = 0 ∨ x = 3 ∨ x = -3 := by
  by_cases hy : y = 0
  · subst hy
    have : x * ((x - 3) * (x + 3)) = 0 := by linear_combination -h
    rcases mul_eq_zero.1 this with h0 | h0
    · left; exact h0
    · rcases mul_eq_zero.1 h0 with h1 | h1
      · right; left; linarith
      · right; right; linarith
  · by_cases hx : x = 0
    · left; exact hx
    exfalso
    exact E9D.r2_rat (y / x) ((x ^ 2 + 9) / x) (div_ne_zero hy hx) (by
      rw [div_pow, div_pow, show y ^ 4 = (y ^ 2) ^ 2 by ring, h]
      field_simp; ring)

theorem rank_zero_of_finite_fibers (W : WeierstrassCurve ℚ) (S : Type) [Finite S]
    (g : W.toAffine.Point → S) (hg : ∀ s, (g ⁻¹' {s}).Finite) :
    Module.finrank ℤ W.toAffine.Point = 0 := by
  haveI : Finite W.toAffine.Point := by
    have h : (Set.univ : Set W.toAffine.Point) = ⋃ s, g ⁻¹' {s} := by
      ext P; simp
    exact Set.finite_univ_iff.mp (h ▸ Set.finite_iUnion hg)
  apply Module.finrank_eq_zero_of_rank_eq_zero
  rw [rank_eq_zero_iff]
  intro P
  refine ⟨(addOrderOf P : ℤ), ?_, ?_⟩
  · exact_mod_cast (addOrderOf_pos P).ne'
  · rw [natCast_zsmul]; exact addOrderOf_nsmul_eq_zero P

theorem rank_zero_of_finite_x (A B : ℚ) (X : Finset ℚ)
    (hX : ∀ x y : ℚ, y ^ 2 = x ^ 3 + A * x + B → x ∈ X) :
    Module.finrank ℤ (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℚ).toAffine.Point = 0 := by
  classical
  let g : (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℚ).toAffine.Point → Option ({x // x ∈ X} × Bool) :=
    fun P => match P with
    | .zero => none
    | @Point.some _ _ _ x y h => some (⟨x, hX x y (by
        have he := (WeierstrassCurve.Affine.equation_iff _ _).1 h.1
        simp at he; linear_combination he)⟩, decide (0 ≤ y))
  refine rank_zero_of_finite_fibers _ _ g (fun s => ?_)
  apply Set.Subsingleton.finite
  intro P hP Q hQ
  have hPQ : g P = g Q := (Set.mem_singleton_iff.1 hP).trans (Set.mem_singleton_iff.1 hQ).symm
  rcases P with _ | ⟨x, y, h⟩ <;> rcases Q with _ | ⟨x', y', h'⟩
  · rfl
  · simp [g] at hPQ
  · simp [g] at hPQ
  · simp only [g, Option.some.injEq, Prod.mk.injEq, Subtype.mk.injEq, decide_eq_decide] at hPQ
    obtain ⟨rfl, hb⟩ := hPQ
    have e1 := (WeierstrassCurve.Affine.equation_iff _ _).1 h.1
    have e2 := (WeierstrassCurve.Affine.equation_iff _ _).1 h'.1
    simp at e1 e2
    have hsq : y ^ 2 = y' ^ 2 := by linear_combination e1 - e2
    have hyy : y = y' := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h1 | h1
      · exact h1
      · by_cases hy : 0 ≤ y
        · have := hb.1 hy; linarith
        · have : ¬ 0 ≤ y' := fun h2 => hy (hb.2 h2)
          exfalso; linarith
    subst hyy
    rfl

/-- y^2 = x^3 - 9x (3 is not a congruent number) has rank 0 over Q. -/
theorem E9_rank_zero :
    Module.finrank ℤ (⟨0, 0, 0, -9, 0⟩ : WeierstrassCurve ℚ).toAffine.Point = 0 :=
  rank_zero_of_finite_x (-9) 0 {0, 3, -3} (fun x y h => by
    rcases E9_rat_x x y (by linear_combination h) with rfl | rfl | rfl <;> norm_num)

end E9

#print axioms E9.E9_rat_x
#print axioms E9.E9_rank_zero
