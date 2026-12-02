import Mathlib

/-! /solve run 2 step 13, kbk rapid round 1: the rank-0 project for 32a (y² = x³ - x).
Rung 1 (clearing denominators): a rational point (p/q, y) gives an integer pq(p² - q²) that is the
square of the rational y·q², and a rational whose square is an integer is itself an integer.
So every rational point produces an INTEGER square pq(p²-q²) = m² - the entry to the descent. -/

theorem rank0_clear (p q : ℤ) (hq : q ≠ 0) (y : ℚ)
    (h : y ^ 2 = ((p : ℚ) / q) ^ 3 - (p : ℚ) / q) :
    ((y * (q : ℚ) ^ 2) ^ 2 : ℚ) = ((p * q * (p ^ 2 - q ^ 2) : ℤ) : ℚ) := by
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  rw [mul_pow, h]
  push_cast
  field_simp

theorem rat_sq_int_is_int (r : ℚ) (n : ℤ) (h : r ^ 2 = n) : ∃ m : ℤ, (m : ℚ) = r := by
  have h1 : (r ^ 2).den = 1 := by rw [h]; exact Rat.den_intCast n
  rw [Rat.den_pow] at h1
  have hden : r.den = 1 := by
    rcases Nat.pow_eq_one.1 h1 with h2 | h2
    · exact h2
    · norm_num at h2
  exact ⟨r.num, (Rat.den_eq_one_iff r).1 hden⟩

theorem rank0_integer_square (p q : ℤ) (hq : q ≠ 0) (y : ℚ)
    (h : y ^ 2 = ((p : ℚ) / q) ^ 3 - (p : ℚ) / q) :
    ∃ m : ℤ, m ^ 2 = p * q * (p ^ 2 - q ^ 2) := by
  obtain ⟨m, hm⟩ := rat_sq_int_is_int _ _ (rank0_clear p q hq y h)
  refine ⟨m, ?_⟩
  have := rank0_clear p q hq y h
  rw [← hm] at this
  exact_mod_cast this
