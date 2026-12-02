import Mathlib
/- /solve run 7 step 7 kbk round 1: THE TWIST LAW for the congruent-number family, any finite field of odd char:
   #{y^2 = x^3 - n^2 x} - q = chi(n) * (#{y^2 = x^3 - x} - q). -/
open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem count_eq_sum_chi (hF : ringChar F ≠ 2) (a : F) :
    ((univ.filter fun xy : F × F => xy.2 ^ 2 = xy.1 ^ 3 - a * xy.1).card : ℤ) =
      ∑ x : F, (quadraticChar F (x ^ 3 - a * x) + 1) := by
  rw [card_filter, Fintype.sum_prod_type]
  push_cast
  refine sum_congr rfl fun x _ => ?_
  rw [← quadraticChar_card_sqrts hF (x ^ 3 - a * x), Set.toFinset_setOf]
  push_cast [card_filter]
  rfl

theorem sum_chi_twist (n : F) (hn : n ≠ 0) :
    ∑ x : F, quadraticChar F (x ^ 3 - n ^ 2 * x) =
      quadraticChar F n * ∑ t : F, quadraticChar F (t ^ 3 - 1 * t) := by
  rw [mul_sum]
  refine (Fintype.sum_equiv (Equiv.mulLeft₀ n hn) _ _ fun t => ?_).symm
  show _ = quadraticChar F ((n * t) ^ 3 - n ^ 2 * (n * t))
  rw [show (n * t) ^ 3 - n ^ 2 * (n * t) = n ^ 3 * (t ^ 3 - 1 * t) by ring, map_mul]
  congr 1
  rw [pow_succ, map_mul, quadraticChar_sq_one' hn, one_mul]

theorem twist_law (hF : ringChar F ≠ 2) (n : F) (hn : n ≠ 0) :
    ((univ.filter fun xy : F × F => xy.2 ^ 2 = xy.1 ^ 3 - n ^ 2 * xy.1).card : ℤ) - Fintype.card F =
      quadraticChar F n *
        (((univ.filter fun xy : F × F => xy.2 ^ 2 = xy.1 ^ 3 - 1 * xy.1).card : ℤ) - Fintype.card F) := by
  rw [count_eq_sum_chi hF, count_eq_sum_chi hF, sum_add_distrib, sum_add_distrib, sum_chi_twist n hn]
  simp [card_univ]

#print axioms twist_law
