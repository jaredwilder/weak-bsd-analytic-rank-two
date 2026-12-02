import Mathlib

/-! /solve step 5 (/jspace) kernel tests: the local data of the two first-curve candidates is decidable.
E32 : y^2 = x^3 - x (CM by Z[i]); E11 : y^2 + y = x^3 - x^2 - 10x - 20 (11a1).
Affine point counts mod p give a_p = p - #affine. CM signature: a_p(E32) = 0 for p = 3 mod 4. -/

def cntE32 (p : ℕ) [NeZero p] : ℕ :=
  ((Finset.univ : Finset (ZMod p × ZMod p)).filter (fun q => q.2 ^ 2 = q.1 ^ 3 - q.1)).card

def cntE11 (p : ℕ) [NeZero p] : ℕ :=
  ((Finset.univ : Finset (ZMod p × ZMod p)).filter
    (fun q => q.2 ^ 2 + q.2 = q.1 ^ 3 - q.1 ^ 2 - 10 * q.1 - 20)).card

-- CM signature of E32 at inert primes 3, 7, 11: a_p = 0
theorem e32_inert : cntE32 3 = 3 ∧ cntE32 7 = 7 ∧ cntE32 11 = 11 := by decide
-- E32 at split primes 5, 13: a_5 = -2, a_13 = 6
theorem e32_split : cntE32 5 = 7 ∧ cntE32 13 = 7 := by decide
-- 11a1: a_3 = -1, a_5 = 1, a_7 = -2, a_13 = 4 (the q-expansion of eta(z)^2 eta(11z)^2)
theorem e11_ap : cntE11 3 = 4 ∧ cntE11 5 = 4 ∧ cntE11 7 = 9 ∧ cntE11 13 = 9 := by decide
