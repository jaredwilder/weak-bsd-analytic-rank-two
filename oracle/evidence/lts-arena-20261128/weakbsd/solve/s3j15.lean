import Mathlib

/-! /solve run 3 step 15 (/jspace): the y-even branch's final rungs. p·q = a², coprime, nonneg ⟹
p = r², q = s²; then b² = r⁴ - s⁴ (a NEW minus-Fermat solution) and x = r⁴ + s⁴ forces |r| < |x|. -/

theorem sq_of_coprime_nonneg {k n w : ℤ} (hg : Int.gcd k n = 1) (h : k * n = w ^ 2) (hk : 0 ≤ k) :
    ∃ a : ℤ, k = a ^ 2 := by
  obtain ⟨a, ha | ha⟩ := Int.sq_of_gcd_eq_one hg h
  · exact ⟨a, ha⟩
  · refine ⟨0, ?_⟩
    have : a ^ 2 = 0 := by nlinarith [sq_nonneg a]
    rw [ha, this]; ring

theorem final_descent {a b x p q : ℤ} (h1 : b ^ 2 = p ^ 2 - q ^ 2) (h2 : a ^ 2 = p * q)
    (h3 : x = p ^ 2 + q ^ 2) (hg : Int.gcd p q = 1) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∃ r s : ℤ, r ^ 4 - s ^ 4 = b ^ 2 ∧ x = r ^ 4 + s ^ 4 := by
  obtain ⟨r, hr⟩ := sq_of_coprime_nonneg hg h2.symm hp
  obtain ⟨s, hs⟩ := sq_of_coprime_nonneg (by rw [Int.gcd_comm]; exact hg)
    (by rw [mul_comm]; exact h2.symm) hq
  refine ⟨r, s, ?_, ?_⟩
  · rw [h1, hr, hs]; ring
  · rw [h3, hr, hs]; ring

theorem final_size {r s x : ℤ} (hx : x = r ^ 4 + s ^ 4) (hs : s ≠ 0) :
    r.natAbs < x.natAbs := by
  have hs4 : 0 < s ^ 4 := by positivity
  have hr : |r| ≤ r ^ 4 := by
    rcases eq_or_ne r 0 with h | h
    · simp [h]
    · have h1 : 1 ≤ |r| := Int.one_le_abs h
      have : |r| ^ 4 = r ^ 4 := by rw [pow_abs]; exact abs_of_nonneg (by positivity)
      have h4 : |r| ^ 1 ≤ |r| ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
      rw [pow_one, this] at h4; exact h4
  have : |r| < |x| := by
    rw [abs_of_pos (by rw [hx]; positivity : (0:ℤ) < x)]; linarith
  zify; exact this
