import Mathlib

/-! /solve run 3 step 7 kbk round 1: the triple (y², z, x²) of a coprime minus-Fermat solution is
PRIMITIVE - gcd(y², z) = 1 - the exact hypothesis PythagoreanTriple.coprime_classification' needs. -/

theorem minus_fermat_primitive {x y z : ℤ} (hc : Int.gcd x y = 1) (h : x ^ 4 - y ^ 4 = z ^ 2) :
    Int.gcd (y ^ 2) z = 1 := by
  rw [← Int.isCoprime_iff_gcd_eq_one] at hc ⊢
  have h1 : IsCoprime (y ^ 2) (x ^ 4) := (hc.symm.pow (m := 2) (n := 4))
  have h2 : IsCoprime (y ^ 2) (x ^ 4 + y ^ 2 * (-(y ^ 2))) := h1.add_mul_left_right _
  have h3 : x ^ 4 + y ^ 2 * (-(y ^ 2)) = z ^ 2 := by linear_combination h
  rw [h3] at h2
  exact IsCoprime.of_mul_right_left (by simpa [sq] using h2)
