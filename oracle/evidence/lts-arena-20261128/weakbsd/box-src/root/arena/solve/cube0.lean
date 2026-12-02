import Mathlib

open Finset

/-- CM vanishing at inert primes, in general: if cubing is a bijection on the finite field
    (q ≡ 2 mod 3), then Σχ(x^3 + B) = 0 for EVERY B, so every curve y^2 = x^3 + B has a_p = 0. -/
theorem chi_sum_cube_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hc : Function.Bijective (fun x : F => x ^ 3)) (hF : ringChar F ≠ 2) (B : F) :
    ∑ x : F, quadraticChar F (x ^ 3 + B) = 0 := by
  have e1 : ∑ x : F, quadraticChar F (x ^ 3 + B) = ∑ y : F, quadraticChar F (y + B) :=
    Equiv.sum_comp (Equiv.ofBijective _ hc) (fun y => quadraticChar F (y + B))
  have e2 : ∑ y : F, quadraticChar F (y + B) = ∑ z : F, quadraticChar F z :=
    Equiv.sum_comp (Equiv.addRight B) (fun z => quadraticChar F z)
  rw [e1, e2, quadraticChar_sum_zero hF]

#print axioms chi_sum_cube_zero
