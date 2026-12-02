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
