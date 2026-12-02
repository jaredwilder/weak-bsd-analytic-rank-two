
/-- UNCONDITIONAL and NON-DEGENERATE: at the shift (a, b) = (0, 1/4) of y² = x³ - x, for Re s > 3/2 the Mellin
transform of the weight-2 CM kernel is π^{-s} Γ(s) Σ (m + 1/4) / (n² + (m + 1/4)²)^s - no hypotheses. -/
theorem cmKernel_mellin_quarter {s : ℂ} (hs : 3 / 2 < s.re) :
    HasSum (fun nm : ℤ × ℤ => (Real.pi : ℂ) ^ (-s) * Complex.Gamma s * ((nm.2 + (1 / 4 : ℝ) : ℝ) : ℂ) /
        (((nm.1 + (0 : ℝ)) ^ 2 + (nm.2 + (1 / 4 : ℝ)) ^ 2 : ℝ) : ℂ) ^ s)
      (mellin (fun t : ℝ => ((HurwitzZeta.evenKernel ((0 : ℝ) : UnitAddCircle) t *
        HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) t : ℝ) : ℂ)) s) := by
  refine cmKernel_mellin 0 (1 / 4) (by linarith) ?_
  have h := cm_summable_shifted (a := 0) (b := 1 / 4) (by norm_num) (by norm_num [abs_of_pos]) hs
  have h2 := (finTwoArrowEquiv ℤ).symm.summable_iff.mpr h
  refine h2.congr (fun nm => ?_)
  simp [finTwoArrowEquiv]
  rw [show ((nm.2 : ℂ) + 4⁻¹) = (((nm.2 : ℝ) + 4⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_eq_abs]
