import Mathlib

/-! /solve run 3 step 6 (/thinkbigger): the parity rung of the minus-Fermat descent.
If x is even and y is odd then x⁴ - y⁴ = z² is impossible (z² ≡ 3 mod 4). With gcd(x,y)=1 (s3j5) this
forces x odd in any minimal solution - the case split the Pythagorean classification needs. -/

theorem minus_fermat_not_x_even (k m z : ℤ) :
    (2 * k) ^ 4 - (2 * m + 1) ^ 4 ≠ z ^ 2 := by
  intro h
  have h4 := congrArg (Int.cast : ℤ → ZMod 4) h
  push_cast at h4
  generalize (k : ZMod 4) = a at h4
  generalize (m : ZMod 4) = b at h4
  generalize (z : ZMod 4) = c at h4
  revert a b c
  decide
