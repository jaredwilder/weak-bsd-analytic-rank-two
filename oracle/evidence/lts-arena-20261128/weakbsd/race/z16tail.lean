
/- /solve#3 step 18 (/thinkbigger): the Hecke L-series converges ABSOLUTELY on Re s > 3/2 (fiberwise norm
   bound by the lattice), so its abscissa of absolute convergence is ≤ 3/2 - x5's last analytic hypothesis. -/
theorem hc_LSeriesSummable {s : ℂ} (hs : 3 / 2 < s.re) : LSeriesSummable (fun n => (hc n : ℂ)) s := by
  have hn := (latF_summable hs).norm
  have hf := hn.hasSum.tsum_fiberwise latN
  refine Summable.of_norm_bounded hf.summable (fun n => ?_)
  rw [← fiber_tsum]
  exact norm_tsum_le_tsum_norm (hn.subtype _)

theorem hc_abscissa :
    LSeries.abscissaOfAbsConv (fun n => (hc n : ℂ)) ≤ ((3 / 2 : ℝ) : EReal) :=
  LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    (fun y hy => hc_LSeriesSummable (by simpa using hy))

#print axioms hc_abscissa
