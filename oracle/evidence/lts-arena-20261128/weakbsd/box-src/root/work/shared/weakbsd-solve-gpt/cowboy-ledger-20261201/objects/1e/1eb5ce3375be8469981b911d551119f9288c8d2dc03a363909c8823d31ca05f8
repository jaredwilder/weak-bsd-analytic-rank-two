import Mathlib

/-! /solve run 3 step 9 (/jspace): the size measure question from step 8 RESOLVED - |x| works.
x² = m² + n² with n ≠ 0 forces m² < x², hence |m| < |x|. And n = 0 is impossible because it gives
z = 0. So the y-odd descent strictly shrinks |x|. -/

theorem descent_size {x m n : ℤ} (h3 : x ^ 2 = m ^ 2 + n ^ 2) (hn : n ≠ 0) :
    m.natAbs < x.natAbs := by
  have hn2 : 0 < n ^ 2 := by positivity
  have hlt : m ^ 2 < x ^ 2 := by linarith
  by_contra hc
  push_neg at hc
  have hle : (x.natAbs : ℤ) ^ 2 ≤ (m.natAbs : ℤ) ^ 2 := by
    have := Nat.pow_le_pow_left hc 2
    exact_mod_cast this
  rw [Int.natAbs_sq, Int.natAbs_sq] at hle
  linarith

theorem descent_n_ne_zero {x y z m n : ℤ} (hz : z ≠ 0) (h : x ^ 4 - y ^ 4 = z ^ 2)
    (h1 : y ^ 2 = m ^ 2 - n ^ 2) (h3 : x ^ 2 = m ^ 2 + n ^ 2) : n ≠ 0 := by
  rintro rfl
  have hx : x ^ 4 = (m ^ 2) ^ 2 := by rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, h3]; ring
  have hy : y ^ 4 = (m ^ 2) ^ 2 := by rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, h1]; ring
  have : z ^ 2 = 0 := by rw [← h, hx, hy]; ring
  exact hz (pow_eq_zero_iff two_ne_zero |>.1 this)
