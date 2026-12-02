
section G6count
open Finset
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem count_G6_eq (hF : ringChar F ≠ 2) :
    (univ.filter fun xy : F × F => xy.2 ^ 2 = xy.1 ^ 3 + 6 * xy.1 ^ 2 + xy.1).card =
      (univ.filter fun xy : F × F => xy.2 ^ 2 = xy.1 ^ 3 - xy.1).card := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have hS : ∑ x : F, quadraticChar F (x ^ 3 + 6 * x ^ 2 + x) =
      ∑ x : F, quadraticChar F (x ^ 3 - x) := by
    have iso := sum_chi_isog hF (-3) 2 h2
    have l : ∑ x : F, quadraticChar F (x ^ 3 + 6 * x ^ 2 + x) =
        ∑ x : F, quadraticChar F (x * (x ^ 2 - 2 * (-3) * x + ((-3) ^ 2 - 4 * 2))) :=
      Finset.sum_congr rfl fun x _ => by congr 1; ring
    have r : ∑ x : F, quadraticChar F (x * (x ^ 2 + (-3) * x + 2)) =
        ∑ x : F, quadraticChar F (x ^ 3 - x) := by
      refine (Fintype.sum_equiv (Equiv.addRight (-1 : F)) _ _ (fun x => ?_))
      simp only [Equiv.coe_addRight]
      congr 1; ring
    rw [l, ← iso, r]
  have A := count_eq_sum_chi_gen hF (fun x => x ^ 3 + 6 * x ^ 2 + x)
  have B := count_eq_sum_chi_gen hF (fun x => x ^ 3 - x)
  try simp only at A B
  have : ((univ.filter fun xy : F × F => xy.2 ^ 2 = xy.1 ^ 3 + 6 * xy.1 ^ 2 + xy.1).card : ℤ) =
      (univ.filter fun xy : F × F => xy.2 ^ 2 = xy.1 ^ 3 - xy.1).card := by
    rw [A, B, Finset.sum_add_distrib, Finset.sum_add_distrib, hS]
  exact_mod_cast this
end G6count
