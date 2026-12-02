import Mathlib

/-! /solve run 2 step 12 (/thinkbigger) probe. Rank 0 of 32a (y² = x³ - x) is classically equivalent to
"1 is not a congruent number", which is Fermat's right-triangle theorem: x⁴ - y⁴ = z² has no solution with
x y z ≠ 0. Does the pinned Mathlib carry Fermat's n = 4 descent? -/

#check @not_fermat_42
#check @Fermat42
#check @fermatLastTheoremFour
#check @Int.sq_add_sq_of_two_mul_sq
