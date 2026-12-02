import Mathlib

/-! /solve run 3 step 11 (/impossible): the y-even wall. Rung: classify (z, y², x²) with z odd. -/

theorem minus_fermat_classify_y_even {x y z : ℤ} (hc : Int.gcd z (y ^ 2) = 1) (hz : z % 2 = 1)
    (hx : x ≠ 0) (h : x ^ 4 - y ^ 4 = z ^ 2) :
    ∃ m n : ℤ, z = m ^ 2 - n ^ 2 ∧ y ^ 2 = 2 * m * n ∧ x ^ 2 = m ^ 2 + n ^ 2 ∧
      Int.gcd m n = 1 ∧ ((m % 2 = 0 ∧ n % 2 = 1) ∨ (m % 2 = 1 ∧ n % 2 = 0)) ∧ 0 ≤ m := by
  have hp : PythagoreanTriple z (y ^ 2) (x ^ 2) := by
    unfold PythagoreanTriple; linear_combination -h
  have hpos : 0 < x ^ 2 := by positivity
  exact hp.coprime_classification' hc hz hpos

#check @Int.sq_of_gcd_eq_one
