import Mathlib

/-- Any field: a monic quadratic whose discriminant is not a square has no root. Closes every
    pull-back quadratic x^2 + (a - t) x + b with one non-square check. -/
theorem quad_no_root {K : Type*} [Field K] (p q : K) (hd : ∀ r : K, r ^ 2 ≠ p ^ 2 - 4 * q) (x : K) :
    x ^ 2 + p * x + q ≠ 0 := by
  intro h
  exact hd (2 * x + p) (by linear_combination 4 * h)

#print axioms quad_no_root
