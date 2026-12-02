import Mathlib

/-! /solve run 3 step 12 (/thinkbigger): the square-splitting engine of the y-even descent, sign-clean.
A nonnegative coprime factor of a square is itself a square. Used twice in the y-even branch
(k·n = (y/2)² and p·q = a²). -/

theorem sq_of_coprime_nonneg {k n w : ℤ} (hg : Int.gcd k n = 1) (h : k * n = w ^ 2) (hk : 0 ≤ k) :
    ∃ a : ℤ, k = a ^ 2 := by
  obtain ⟨a, ha | ha⟩ := Int.sq_of_gcd_eq_one hg h
  · exact ⟨a, ha⟩
  · refine ⟨0, ?_⟩
    have : a ^ 2 = 0 := by nlinarith [sq_nonneg a]
    rw [ha, this]; ring

/-- Both factors at once (gcd is symmetric). -/
theorem sq_sq_of_coprime_nonneg {k n w : ℤ} (hg : Int.gcd k n = 1) (h : k * n = w ^ 2)
    (hk : 0 ≤ k) (hn : 0 ≤ n) : (∃ a : ℤ, k = a ^ 2) ∧ ∃ b : ℤ, n = b ^ 2 :=
  ⟨sq_of_coprime_nonneg hg h hk,
    sq_of_coprime_nonneg (by rw [Int.gcd_comm]; exact hg) (by rw [mul_comm]; exact h) hn⟩
