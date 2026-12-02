import Mathlib

/-! /solve run 3 step 3 (/jspace): reuse Mathlib's own Fermat-42 descent machinery for the minus sign.
Idea J1: the triple (z², 2x²y², x⁴+y⁴) from s3t2 is Pythagorean; Mathlib's Int.sq_of_coprime and
PythagoreanTriple classification are the descent's engine. Shot: the triple is Pythagorean. -/

theorem minus_fermat_pyth (x y z : ℤ) (h : x ^ 4 - y ^ 4 = z ^ 2) :
    PythagoreanTriple (z ^ 2) (2 * x ^ 2 * y ^ 2) (x ^ 4 + y ^ 4) := by
  unfold PythagoreanTriple
  have : z ^ 2 = x ^ 4 - y ^ 4 := h.symm
  rw [this]; ring

/-! Idea J2: the minus equation is ALSO Pythagorean directly: (y²)² + z² = (x²)². -/
theorem minus_fermat_pyth2 (x y z : ℤ) (h : x ^ 4 - y ^ 4 = z ^ 2) :
    PythagoreanTriple (y ^ 2) z (x ^ 2) := by
  unfold PythagoreanTriple
  linear_combination -h

#check @Fermat42.coprime_of_minimal
#check @Fermat42.exists_minimal
