import Mathlib

open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Over ANY finite field of char not 2, 3, the character sums of y^2 = x^3 - 15x + 22 and
    y^2 = x^3 + 1 agree (shift by 2, the 2-isogeny sum law with a = 6, b = -3, scale by 4, shift by 1). -/
theorem C15_chi_sum (sum_chi_isog : ∀ (a b : F), b ≠ 0 →
      ∑ x : F, quadraticChar F (x * (x ^ 2 + a * x + b)) =
        ∑ x : F, quadraticChar F (x * (x ^ 2 - 2 * a * x + (a ^ 2 - 4 * b))))
    (hF2 : ringChar F ≠ 2) (h3 : (3 : F) ≠ 0) :
    ∑ x : F, quadraticChar F (x ^ 3 - 15 * x + 22) = ∑ x : F, quadraticChar F (x ^ 3 + 1) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF2
  have h4 : (4 : F) ≠ 0 := by
    have h : (2 : F) * 2 ≠ 0 := mul_ne_zero h2 h2
    rwa [show (2 : F) * 2 = 4 by norm_num] at h
  have h8 : (8 : F) ≠ 0 := by
    have h : (2 : F) * 4 ≠ 0 := mul_ne_zero h2 h4
    rwa [show (2 : F) * 4 = 8 by norm_num] at h
  have e1 : ∑ x : F, quadraticChar F (x ^ 3 - 15 * x + 22) =
      ∑ X : F, quadraticChar F (X * (X ^ 2 + 6 * X + (-3))) :=
    Fintype.sum_equiv (Equiv.subRight (2 : F)) _ _ (fun x => by
      simp only [Equiv.subRight_apply]; congr 1; ring)
  have e2 := sum_chi_isog (6 : F) (-3) (neg_ne_zero.2 h3)
  have e3 : ∑ Z : F, quadraticChar F (Z * (Z ^ 2 - 3 * Z + 3)) =
      ∑ X : F, quadraticChar F (X * (X ^ 2 - 2 * 6 * X + (6 ^ 2 - 4 * (-3)))) :=
    Fintype.sum_equiv (Equiv.mulLeft₀ (4 : F) h4) _ _ (fun Z => by
      show quadraticChar F (Z * (Z ^ 2 - 3 * Z + 3)) =
        quadraticChar F ((4 * Z) * ((4 * Z) ^ 2 - 2 * 6 * (4 * Z) + (6 ^ 2 - 4 * (-3))))
      have : (4 * Z) * ((4 * Z) ^ 2 - 2 * 6 * (4 * Z) + (6 ^ 2 - 4 * (-3))) =
          8 ^ 2 * (Z * (Z ^ 2 - 3 * Z + 3)) := by ring
      rw [this, map_mul (quadraticChar F) ((8 : F) ^ 2), quadraticChar_sq_one' h8, one_mul])
  have e4 : ∑ u : F, quadraticChar F (u ^ 3 + 1) =
      ∑ Z : F, quadraticChar F (Z * (Z ^ 2 - 3 * Z + 3)) :=
    Fintype.sum_equiv (Equiv.addRight (1 : F)) _ _ (fun u => by
      simp only [Equiv.coe_addRight]; congr 1; ring)
  rw [e1, e2, ← e3, ← e4]

#print axioms C15_chi_sum
