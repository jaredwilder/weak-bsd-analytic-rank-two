import Mathlib

/-! /solve run 3 step 17 (/jspace): the RANK-0 BRIDGE via the doubling map. For P = (x,y) on
y² = x³ - x with y ≠ 0, X = x(2P) = ((x²+1)/(2y))² and X ∓ 1 are BOTH squares too:
X - 1 = ((x²-2x-1)/(2y))², X + 1 = ((x²+2x-1)/(2y))². So X⁴... X² - 1 = (product)², i.e. a⁴ - 1 = c²
with a = (x²+1)/(2y): a rational point on the minus-Fermat quartic, which not_fermat_42_minus kills. -/

theorem doubling_squares (x y : ℚ) (hy : y ≠ 0) (h : y ^ 2 = x ^ 3 - x) :
    ((x ^ 2 + 1) / (2 * y)) ^ 4 - 1 =
      ((x ^ 2 - 2 * x - 1) * (x ^ 2 + 2 * x - 1) / (4 * y ^ 2)) ^ 2 := by
  have h2y : (2 * y) ≠ 0 := by positivity
  field_simp
  have : (2 * y) ^ 4 = 16 * (x ^ 3 - x) ^ 2 := by rw [mul_pow, show y ^ 4 = (y ^ 2) ^ 2 by ring, h]; ring
  nlinarith [this, h, sq_nonneg y]
