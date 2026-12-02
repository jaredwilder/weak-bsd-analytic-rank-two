
/- /solve run 6 step 14 (/thinkbigger): Λ_E32 IS the Mellin transform of the two lattice kernels,
and therefore the explicit lattice series (lat1_mellin + lat2_mellin). -/
theorem LambdaE32_eq_mellin (s : ℂ) :
    LambdaE32 s =
      mellin (fun t => ((HurwitzZeta.evenKernel ((0 : ℝ) : UnitAddCircle) t *
        HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) t : ℝ) : ℂ)) s +
      mellin (fun t => ((HurwitzZeta.evenKernel ((1 / 2 : ℝ) : UnitAddCircle) t *
        HurwitzZeta.oddKernel ((-(1 / 4) : ℝ) : UnitAddCircle) t : ℝ) : ℂ)) s := by
  unfold LambdaE32
  rw [WeakFEPair.Λ_eq_mellin_of_zero _ rfl rfl, WeakFEPair.Λ_eq_mellin_of_zero _ rfl rfl]
  rfl

theorem LambdaE32_hasSum {s : ℂ} (hs : 3 / 2 < s.re) :
    HasSum (fun mn : ℤ × ℤ =>
      Complex.Gamma s * ((1 / 4 : ℂ) * ((Real.pi / 16 : ℝ) : ℂ) ^ (-s) *
        ((((4 * mn.2 + 1 : ℤ) : ℝ) : ℂ) /
          (((((4 * mn.2 + 1 : ℤ) : ℝ)) ^ 2 + (((4 * mn.1 : ℤ) : ℝ)) ^ 2 : ℝ) : ℂ) ^ s)) +
      Complex.Gamma s * ((1 / 4 : ℂ) * ((Real.pi / 16 : ℝ) : ℂ) ^ (-s) *
        ((((4 * mn.2 - 1 : ℤ) : ℝ) : ℂ) /
          (((((4 * mn.2 - 1 : ℤ) : ℝ)) ^ 2 + (((4 * mn.1 + 2 : ℤ) : ℝ)) ^ 2 : ℝ) : ℂ) ^ s)))
      (LambdaE32 s) := by
  rw [LambdaE32_eq_mellin]
  have h2 := lat2_mellin hs
  rw [show ((-(1 / 4) : ℝ)) = (-1 / 4 : ℝ) by ring]
  exact (lat1_mellin hs).add h2

#print axioms LambdaE32_hasSum
