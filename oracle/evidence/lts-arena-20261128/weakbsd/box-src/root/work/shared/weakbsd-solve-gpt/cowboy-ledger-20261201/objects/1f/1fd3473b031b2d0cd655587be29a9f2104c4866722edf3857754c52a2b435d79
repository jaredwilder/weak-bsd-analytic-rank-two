import Mathlib

open Finset

/-- GENERAL 2-isogeny count law for ANY short Weierstrass curve y^2 = x^3 + A x + B with a 2-torsion point (r, 0):
    its character sum equals that of the 2-isogenous curve y^2 = X (X^2 - 6 r X + (9 r^2 - 4 (3 r^2 + A))). -/
theorem chi_sum_two_isog {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (sum_chi_isog : ∀ (a b : F), b ≠ 0 →
      ∑ x : F, quadraticChar F (x * (x ^ 2 + a * x + b)) =
        ∑ x : F, quadraticChar F (x * (x ^ 2 - 2 * a * x + (a ^ 2 - 4 * b))))
    (A B r : F) (hr : r ^ 3 + A * r + B = 0) (hb : 3 * r ^ 2 + A ≠ 0) :
    ∑ x : F, quadraticChar F (x ^ 3 + A * x + B) =
      ∑ X : F, quadraticChar F (X * (X ^ 2 - 2 * (3 * r) * X + ((3 * r) ^ 2 - 4 * (3 * r ^ 2 + A)))) := by
  have e1 : ∑ x : F, quadraticChar F (x ^ 3 + A * x + B) =
      ∑ X : F, quadraticChar F (X * (X ^ 2 + (3 * r) * X + (3 * r ^ 2 + A))) :=
    Fintype.sum_equiv (Equiv.subRight r) _ _ (fun x => by
      simp only [Equiv.subRight_apply]; congr 1; linear_combination hr)
  rw [e1, sum_chi_isog (3 * r) (3 * r ^ 2 + A) hb]

#print axioms chi_sum_two_isog
