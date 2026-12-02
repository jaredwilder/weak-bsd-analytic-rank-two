
/-! /solve#2 step 11 (/impossible): η³ half of Λ(1) > 0 for E32 - oddKernel (1/4) x > 0 for every x ≥ 1, by
pairing n = j with n = -j-1 in the ℤ-sum and pair_domination at y = x/16. -/
open HurwitzZeta
#check @HasSum.nat_add_neg_add_one

theorem oddKernel_quarter_pos {x : ℝ} (hx : 1 ≤ x) : 0 < oddKernel ((1 / 4 : ℝ) : UnitAddCircle) x := by
  have hx0 : 0 < x := by linarith
  have h := hasSum_int_oddKernel (1 / 4) hx0
  have hp := h.nat_add_neg_add_one
  have hy : (1 : ℝ) / 16 ≤ x / 16 := by linarith
  -- each paired term is positive
  have hterm : ∀ j : ℕ, 0 < ((j : ℤ) + (1 / 4 : ℝ)) * Real.exp (-Real.pi * (((j : ℤ) : ℝ) + 1 / 4) ^ 2 * x)
      + (((-(j + 1 : ℤ)) : ℝ) + 1 / 4) * Real.exp (-Real.pi * (((-(j + 1 : ℤ)) : ℤ) + (1 / 4 : ℝ)) ^ 2 * x) := by
    intro j
    have hd := pair_domination j hy
    push_cast at hd ⊢
    have e1 : ((j : ℝ) + 1 / 4) * Real.exp (-Real.pi * ((j : ℝ) + 1 / 4) ^ 2 * x)
        = (4 * j + 1) / 4 * Real.exp (-Real.pi * (4 * j + 1) ^ 2 * (x / 16)) := by
      congr 1 <;> [ring; (congr 1; ring)]
    have e2 : (-((j : ℝ) + 1) + 1 / 4) * Real.exp (-Real.pi * (-((j : ℝ) + 1) + 1 / 4) ^ 2 * x)
        = -((4 * j + 3) / 4 * Real.exp (-Real.pi * (4 * j + 3) ^ 2 * (x / 16))) := by
      rw [show (-((j : ℝ) + 1) + 1 / 4) = -((4 * j + 3) / 4) by ring, neg_mul]
      congr 2; congr 1; ring
    rw [e1, e2]
    linarith
  rw [← hp.tsum_eq]
  refine lt_of_lt_of_le ?_ (hp.summable.le_tsum 0 (fun j _ => ?_))
  · have := hterm 0; push_cast at this ⊢; linarith
  · have := (hterm j).le; push_cast at this ⊢; linarith
