
/-- KBK process r20: wire the classes to the curve. If x = m/e² on y² = x³ + 100x has m = 2s² (resp. 10s²)
with m, e coprime, the curve equation produces the impossible quartic of no_class2 (resp. no_class10). -/
theorem odd_of_coprime_even {m e : ℤ} (hco : IsCoprime m e) (hm : (2 : ℤ) ∣ m) : e % 2 = 1 := by
  by_contra hne
  have h2e : (2 : ℤ) ∣ e := by omega
  have := hco.isUnit_of_dvd' hm h2e
  rcases Int.isUnit_iff.1 this with h | h <;> omega

theorem class2_empty (s e Y : ℤ) (hs : s ≠ 0) (hco : IsCoprime (2 * s ^ 2) e)
    (h : Y ^ 2 = 2 * s ^ 2 * ((2 * s ^ 2) ^ 2 + 100 * e ^ 4)) : False := by
  have he := odd_of_coprime_even hco ⟨s ^ 2, rfl⟩
  have hY : (2 * s) ^ 2 ∣ Y ^ 2 := ⟨2 * s ^ 4 + 50 * e ^ 4, by rw [h]; ring⟩
  obtain ⟨w, hw⟩ := (Int.pow_dvd_pow_iff two_ne_zero).1 hY
  have h2s : (2 * s) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero two_ne_zero hs)
  have hw2 : w ^ 2 = 2 * s ^ 4 + 50 * e ^ 4 := by
    have e2 : (2 * s) ^ 2 * w ^ 2 = (2 * s) ^ 2 * (2 * s ^ 4 + 50 * e ^ 4) := by
      rw [← mul_pow, ← hw, h]; ring
    exact mul_left_cancel₀ h2s e2
  exact no_class2 s e w hw2 (Or.inr he)

theorem class10_empty (s e Y : ℤ) (hs : s ≠ 0) (hco : IsCoprime (10 * s ^ 2) e)
    (h : Y ^ 2 = 10 * s ^ 2 * ((10 * s ^ 2) ^ 2 + 100 * e ^ 4)) : False := by
  have he := odd_of_coprime_even hco ⟨5 * s ^ 2, by ring⟩
  have hY : (10 * s) ^ 2 ∣ Y ^ 2 := ⟨10 * s ^ 4 + 10 * e ^ 4, by rw [h]; ring⟩
  obtain ⟨w, hw⟩ := (Int.pow_dvd_pow_iff two_ne_zero).1 hY
  have h2s : (10 * s) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero (by norm_num) hs)
  have hw2 : w ^ 2 = 10 * s ^ 4 + 10 * e ^ 4 := by
    have e2 : (10 * s) ^ 2 * w ^ 2 = (10 * s) ^ 2 * (10 * s ^ 4 + 10 * e ^ 4) := by
      rw [← mul_pow, ← hw, h]; ring
    exact mul_left_cancel₀ h2s e2
  exact no_class10 s e w hw2 (Or.inr he)

#print axioms class2_empty
#print axioms class10_empty
