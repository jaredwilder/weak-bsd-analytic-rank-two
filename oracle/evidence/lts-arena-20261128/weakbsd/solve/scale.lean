import Mathlib

open Finset

/-- Isomorphism invariance of the count law: y^2 = x^3 + A x + B and y^2 = x^3 + A u^4 x + B u^6
    have the same character sum over any finite field, for any u ≠ 0. -/
theorem chi_sum_scale {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (A B u : F) (hu : u ≠ 0) :
    ∑ x : F, quadraticChar F (x ^ 3 + A * u ^ 4 * x + B * u ^ 6) =
      ∑ x : F, quadraticChar F (x ^ 3 + A * x + B) := by
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
  have hu3 : u ^ 3 ≠ 0 := pow_ne_zero 3 hu
  refine (Fintype.sum_equiv (Equiv.mulLeft₀ (u ^ 2) hu2) _ _ (fun y => ?_)).symm
  show quadraticChar F (y ^ 3 + A * y + B) =
    quadraticChar F ((u ^ 2 * y) ^ 3 + A * u ^ 4 * (u ^ 2 * y) + B * u ^ 6)
  have : (u ^ 2 * y) ^ 3 + A * u ^ 4 * (u ^ 2 * y) + B * u ^ 6 = (u ^ 3) ^ 2 * (y ^ 3 + A * y + B) := by ring
  rw [this, map_mul (quadraticChar F) ((u ^ 3) ^ 2), quadraticChar_sq_one' hu3, one_mul]

#print axioms chi_sum_scale
