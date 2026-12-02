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


/-- 36a4 is the -3 twist of 36a3, by the general twist law: over any finite field with 3 ≠ 0,
    Σχ(x^3 - 135x - 594) = χ(-3) · Σχ(x^3 - 15x + 22). -/
theorem C135_chi_twist {F : Type*} [Field F] [Fintype F] [DecidableEq F] (h3 : (3 : F) ≠ 0) :
    ∑ x : F, quadraticChar F (x ^ 3 - 135 * x - 594) =
      quadraticChar F (-3) * ∑ x : F, quadraticChar F (x ^ 3 + (-15) * x + 22) := by
  rw [← chi_sum_twist (-15) 22 (-3) (neg_ne_zero.2 h3)]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  congr 1; ring

#print axioms C135_chi_twist
