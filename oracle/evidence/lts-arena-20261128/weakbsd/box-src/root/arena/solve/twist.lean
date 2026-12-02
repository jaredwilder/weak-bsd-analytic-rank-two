import Mathlib

open Finset

/-- Quadratic-twist count law: for any d ≠ 0 over any finite field, the twist
    y^2 = x^3 + A d^2 x + B d^3 has character sum χ(d) times that of y^2 = x^3 + A x + B. -/
theorem chi_sum_twist {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (A B d : F) (hd : d ≠ 0) :
    ∑ x : F, quadraticChar F (x ^ 3 + A * d ^ 2 * x + B * d ^ 3) =
      quadraticChar F d * ∑ x : F, quadraticChar F (x ^ 3 + A * x + B) := by
  rw [Finset.mul_sum]
  refine (Fintype.sum_equiv (Equiv.mulLeft₀ d hd) _ _ (fun y => ?_)).symm
  show quadraticChar F d * quadraticChar F (y ^ 3 + A * y + B) =
    quadraticChar F ((d * y) ^ 3 + A * d ^ 2 * (d * y) + B * d ^ 3)
  have : (d * y) ^ 3 + A * d ^ 2 * (d * y) + B * d ^ 3 = d ^ 2 * (d * (y ^ 3 + A * y + B)) := by ring
  rw [this, map_mul (quadraticChar F) (d ^ 2), quadraticChar_sq_one' hd, one_mul, map_mul]

#print axioms chi_sum_twist
