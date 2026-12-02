
/-- UNCONDITIONAL at the base shift: for Re s > 3/2 the Mellin transform of the weight-2 CM kernel is
π^{-s} Γ(s) times the lattice Dirichlet series - no summability hypothesis left. -/
theorem cmKernel_mellin_unshifted {s : ℂ} (hs : 3 / 2 < s.re) :
    HasSum (fun nm : ℤ × ℤ => (Real.pi : ℂ) ^ (-s) * Complex.Gamma s * ((nm.2 + (0 : ℝ) : ℝ) : ℂ) /
        (((nm.1 + (0 : ℝ)) ^ 2 + (nm.2 + (0 : ℝ)) ^ 2 : ℝ) : ℂ) ^ s)
      (mellin (fun t : ℝ => ((HurwitzZeta.evenKernel ((0 : ℝ) : UnitAddCircle) t *
        HurwitzZeta.oddKernel ((0 : ℝ) : UnitAddCircle) t : ℝ) : ℂ)) s) := by
  refine cmKernel_mellin 0 0 (by linarith) ?_
  have h := cm_summable_unshifted hs
  have h2 := (finTwoArrowEquiv ℤ).symm.summable_iff.mpr h
  refine h2.congr (fun nm => ?_)
  simp [finTwoArrowEquiv, Complex.norm_real]
