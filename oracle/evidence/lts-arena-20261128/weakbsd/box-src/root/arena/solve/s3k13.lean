import Mathlib

/-! /solve run 3 step 13 kbk round 1: the FIRST square split of the y-even branch.
y = 2w, m = 2k, y² = 2mn, gcd(m,n) = 1, k,n ≥ 0  ⟹  k = a², n = b². -/

theorem sq_of_coprime_nonneg {k n w : ℤ} (hg : Int.gcd k n = 1) (h : k * n = w ^ 2) (hk : 0 ≤ k) :
    ∃ a : ℤ, k = a ^ 2 := by
  obtain ⟨a, ha | ha⟩ := Int.sq_of_gcd_eq_one hg h
  · exact ⟨a, ha⟩
  · refine ⟨0, ?_⟩
    have : a ^ 2 = 0 := by nlinarith [sq_nonneg a]
    rw [ha, this]; ring

theorem first_split {w k n : ℤ} (h : (2 * w) ^ 2 = 2 * (2 * k) * n)
    (hg : Int.gcd (2 * k) n = 1) (hk : 0 ≤ k) (hn : 0 ≤ n) :
    (∃ a : ℤ, k = a ^ 2) ∧ ∃ b : ℤ, n = b ^ 2 := by
  have hkn : k * n = w ^ 2 := by linarith [h]
  have hg' : Int.gcd k n = 1 := by
    rw [← Int.isCoprime_iff_gcd_eq_one] at hg ⊢
    exact IsCoprime.of_mul_left_right hg
  exact ⟨sq_of_coprime_nonneg hg' hkn hk,
    sq_of_coprime_nonneg (by rw [Int.gcd_comm]; exact hg') (by rw [mul_comm]; exact hkn) hn⟩
