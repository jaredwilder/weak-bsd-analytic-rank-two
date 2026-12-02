
/- /solve#3 step 10 (/thinkbigger): WALL B SHRINKS - equality on Re s > 2 suffices (identity theorem on the
   half-plane Re s > 3/2, given the abscissa of absolute convergence ≤ 3/2). -/
theorem E32_weakBSD_of_walls_re2 (c : ℂ)
    (hA : ∀ n : ℕ, (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℚ).LFunction n = hc n)
    (habs : LSeries.abscissaOfAbsConv (fun n => (hc n : ℂ)) ≤ ((3 / 2 : ℝ) : EReal))
    (hB : ∀ s : ℂ, 2 < s.re → LambdaE32 s * Gnorm c s = LSeries (fun n => (hc n : ℂ)) s) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E32R.E := by
  apply E32_weakBSD_of_two_walls' c hA
  intro s hs
  have hU : IsPreconnected {z : ℂ | 3 / 2 < z.re} := (convex_halfSpace_re_gt (3 / 2)).isPreconnected
  have hf : AnalyticOnNhd ℂ (fun z => LambdaE32 z * Gnorm c z) {z : ℂ | 3 / 2 < z.re} :=
    fun z _ => (LambdaE32_differentiable.mul (Gnorm_differentiable c)).analyticAt z
  have hg : AnalyticOnNhd ℂ (LSeries (fun n => (hc n : ℂ))) {z : ℂ | 3 / 2 < z.re} := by
    intro z hz
    apply LSeries_analyticOnNhd
    exact lt_of_le_of_lt habs (EReal.coe_lt_coe_iff.mpr hz)
  have h3 : (fun z => LambdaE32 z * Gnorm c z) =ᶠ[nhds (3 : ℂ)] LSeries (fun n => (hc n : ℂ)) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (2 : ℝ) < (3 : ℂ).re by norm_num)] with z hz using hB z hz
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hU (show (3 : ℂ) ∈ {z : ℂ | 3 / 2 < z.re} by norm_num) h3 hs

#print axioms E32_weakBSD_of_walls_re2
