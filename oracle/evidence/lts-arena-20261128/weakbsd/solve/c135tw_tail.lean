
/-- 36a4 is the -3 twist of 36a3, by the general twist law: over any finite field with 3 ≠ 0,
    Σχ(x^3 - 135x - 594) = χ(-3) · Σχ(x^3 - 15x + 22). -/
theorem C135_chi_twist {F : Type*} [Field F] [Fintype F] [DecidableEq F] (h3 : (3 : F) ≠ 0) :
    ∑ x : F, quadraticChar F (x ^ 3 - 135 * x - 594) =
      quadraticChar F (-3) * ∑ x : F, quadraticChar F (x ^ 3 + (-15) * x + 22) := by
  rw [← chi_sum_twist (-15) 22 (-3) (neg_ne_zero.2 h3)]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  congr 1; ring

#print axioms C135_chi_twist
