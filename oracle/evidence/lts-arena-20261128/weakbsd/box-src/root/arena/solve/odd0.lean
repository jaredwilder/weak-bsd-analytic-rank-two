import Mathlib

open Finset

/-- CM vanishing for the Q(i) family, in general: if -1 is a non-square (q ≡ 3 mod 4),
    Σχ(x^3 + A x) = 0 for EVERY A, so every curve y^2 = x^3 + A x has a_p = 0 there. -/
theorem chi_sum_odd_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hm : quadraticChar F (-1) = -1) (A : F) :
    ∑ x : F, quadraticChar F (x ^ 3 + A * x) = 0 := by
  have e : ∑ x : F, quadraticChar F (x ^ 3 + A * x) = ∑ x : F, quadraticChar F ((-x) ^ 3 + A * (-x)) :=
    (Equiv.sum_comp (Equiv.neg F) (fun y => quadraticChar F (y ^ 3 + A * y))).symm
  have e2 : ∑ x : F, quadraticChar F ((-x) ^ 3 + A * (-x)) = -∑ x : F, quadraticChar F (x ^ 3 + A * x) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have : (-x) ^ 3 + A * (-x) = -1 * (x ^ 3 + A * x) := by ring
    rw [this, map_mul, hm, neg_one_mul]
  have h := e.trans e2
  linarith

#print axioms chi_sum_odd_zero
