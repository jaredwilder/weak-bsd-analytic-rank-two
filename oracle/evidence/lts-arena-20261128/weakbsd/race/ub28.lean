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

/-! /solve#5 TWISTS: the D = -4 twist y^2 = x^3 + 4x has the SAME point count as y^2 = x^3 - x over every
finite field of odd characteristic (so the same a_p at every odd p). -/

theorem sum_chi_odd_vanish (hF : ringChar F ≠ 2) (h : ¬ IsSquare (-1 : F)) (a : F) :
    ∑ x : F, quadraticChar F (x ^ 3 - a * x) = 0 := by
  have hneg : quadraticChar F (-1) = -1 := (quadraticChar_neg_one_iff_not_isSquare).2 h
  have hS : ∑ x : F, quadraticChar F (x ^ 3 - a * x) = -∑ x : F, quadraticChar F (x ^ 3 - a * x) := by
    conv_lhs => rw [← Fintype.sum_equiv (Equiv.neg F) _ _ (fun _ => rfl)]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun x _ => ?_
    simp only [Equiv.neg_apply]
    rw [show (-x) ^ 3 - a * -x = (-1) * (x ^ 3 - a * x) by ring, map_mul, hneg]
    ring
  linarith

theorem count_minus4_eq (hF : ringChar F ≠ 2) :
    ((univ.filter fun xy : F × F => xy.2 ^ 2 = xy.1 ^ 3 - (-4) * xy.1).card : ℤ) =
      (univ.filter fun xy : F × F => xy.2 ^ 2 = xy.1 ^ 3 - 1 * xy.1).card := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  by_cases hsq : IsSquare (-1 : F)
  · obtain ⟨i, hi⟩ := hsq
    have hi0 : i ≠ 0 := by rintro rfl; simp at hi
    have hn : (2 : F) * i ≠ 0 := mul_ne_zero h2 hi0
    have hn2 : ((2 : F) * i) ^ 2 = -4 := by linear_combination (4 : F) * hi.symm
    have hsq1 : (1 + i) ^ 2 = (2 : F) * i := by linear_combination hi.symm
    have h1i : (1 + i : F) ≠ 0 := by
      intro h; apply hn; rw [← hsq1, h]; ring
    have hchi : quadraticChar F ((2 : F) * i) = 1 := by rw [← hsq1]; exact quadraticChar_sq_one' h1i
    have T := twist_law hF ((2 : F) * i) hn
    rw [hn2, hchi, one_mul] at T
    linarith
  · rw [count_eq_sum_chi hF, count_eq_sum_chi hF, sum_add_distrib, sum_add_distrib,
      sum_chi_odd_vanish hF hsq, sum_chi_odd_vanish hF hsq]

#print axioms count_minus4_eq
