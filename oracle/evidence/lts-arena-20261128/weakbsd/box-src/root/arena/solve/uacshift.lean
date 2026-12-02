import Mathlib

/-- residues that differ by 20 give the same shift x/20 on UnitAddCircle: the race session's 4l-1 and the S5 residue
    (4l+19) % 20 index the same theta block, for every l < 5. -/
theorem uac_shift (l : ℕ) (hl : l < 5) :
    ((((((4 * (l : ℤ) + 19) % 20 : ℤ) : ℝ) / 20 : ℝ)) : UnitAddCircle) =
      (((((4 * (l : ℤ) - 1 : ℤ) : ℝ) / 20 : ℝ)) : UnitAddCircle) := by
  interval_cases l
  · have e : ((((4 * ((0 : ℕ) : ℤ) + 19) % 20 : ℤ) : ℝ) / 20 : ℝ) = (((4 * ((0 : ℕ) : ℤ) - 1 : ℤ) : ℝ) / 20) + 1 := by
      norm_num
    rw [e, AddCircle.coe_add_period]
  all_goals norm_num

/-- and the χ5 weights agree: (4l+19)%20 and 4l-1 have the same square mod 5. -/
theorem sq_mod5_shift (l : ℕ) (hl : l < 5) (q : ℤ) :
    (((4 * (l : ℤ) + 19) % 20) ^ 2 + q ^ 2) % 5 = ((4 * (l : ℤ) - 1) ^ 2 + q ^ 2) % 5 := by
  interval_cases l <;> norm_num <;> omega

#print axioms uac_shift
#print axioms sq_mod5_shift
