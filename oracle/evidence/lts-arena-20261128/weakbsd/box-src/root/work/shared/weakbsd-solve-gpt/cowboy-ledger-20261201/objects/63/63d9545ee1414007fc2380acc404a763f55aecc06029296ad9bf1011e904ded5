import Mathlib
/-! /solve#6 step 11 (/impossible) GENERAL shot at GAP B2's image wall (every congruent curve):
the SIGN obstruction - on y² = x³ − n²x (n > 0) the descent pair (x, x − n) has equal signs, so
half of the 2×2 sign classes are empty. -/

theorem congruent_sign_obstruction (n x y : ℚ) (hn : 0 < n) (he : y ^ 2 = x ^ 3 - n ^ 2 * x)
    (hx0 : x ≠ 0) (hxn : x ≠ n) : (0 < x ↔ 0 < x - n) := by
  have hprod : 0 ≤ x * (x - n) * (x + n) := by
    have : x * (x - n) * (x + n) = y ^ 2 := by rw [he]; ring
    rw [this]; exact sq_nonneg y
  constructor
  · intro hx
    by_contra h
    push_neg at h
    have hlt : x - n < 0 := lt_of_le_of_ne h (sub_ne_zero.mpr hxn)
    have : x * (x - n) * (x + n) < 0 := by
      have h1 : x * (x - n) < 0 := mul_neg_of_pos_of_neg hx hlt
      exact mul_neg_of_neg_of_pos h1 (by linarith)
    linarith
  · intro h; linarith

#print axioms congruent_sign_obstruction
