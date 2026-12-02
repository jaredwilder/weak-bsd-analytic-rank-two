import Mathlib

/-! /solve run 3 step 2 (/thinkbigger): aim at the hardest hole, rank 0 of 32a. Rung: the minus-sign
Fermat equation reduces to the plus-sign one Mathlib already kills, via the classical identity
(x⁴ - y⁴)·(x⁴ + y⁴)... first rung: if x⁴ - y⁴ = z² then z⁴ + 4(xy)⁴ = (x⁴ + y⁴)². -/

theorem minus_fermat_identity (x y z : ℤ) (h : x ^ 4 - y ^ 4 = z ^ 2) :
    z ^ 4 + 4 * (x * y) ^ 4 = (x ^ 4 + y ^ 4) ^ 2 := by
  have : z ^ 4 = (x ^ 4 - y ^ 4) ^ 2 := by rw [h]; ring
  rw [this]; ring

#check @PythagoreanTriple.coprime_classification'
#check @not_fermat_42
