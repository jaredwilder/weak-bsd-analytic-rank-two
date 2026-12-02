import Mathlib

/-- The 2-isogeny on points, over ANY field: a point (x, y) with x ≠ 0 on y^2 = x (x^2 + a x + b) maps to
    (y^2/x^2, y (b - x^2)/x^2) on Y^2 = X (X^2 - 2 a X + (a^2 - 4 b)). The engine of every x-list pull-back. -/
theorem two_isog_point {K : Type*} [Field K] (a b x y : K) (hx : x ≠ 0)
    (h : y ^ 2 = x * (x ^ 2 + a * x + b)) :
    (y * (b - x ^ 2) / x ^ 2) ^ 2 =
      (y ^ 2 / x ^ 2) * ((y ^ 2 / x ^ 2) ^ 2 - 2 * a * (y ^ 2 / x ^ 2) + (a ^ 2 - 4 * b)) := by
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  rw [div_pow, mul_pow, h]
  field_simp
  ring

#print axioms two_isog_point
