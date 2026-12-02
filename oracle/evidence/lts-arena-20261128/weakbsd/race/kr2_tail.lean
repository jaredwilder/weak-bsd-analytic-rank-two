
/-- THE COEFFICIENT CLOSE (any curve, any rank): a cusp form f of width 1 whose q-expansion coefficients are
the Dirichlet coefficients a of E's L-series (summing to E.LSeries far right), with E.LSeries holomorphic on
Re s > 3/2 and analytic order of L f at 1 equal to rank E(ℚ), gives WeakBSD E. The identity theorem carries the
match from Re s > k+1 down to Re s > 3/2; nothing analytic is left per curve. -/
theorem weakBSD_of_cusp_coeff {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] (hw : Γ.strictWidthInfty = 1)
    {k : ℤ} (hk : 0 < k) {F : Type*} [FunLike F ℍ ℂ] [CuspFormClass F Γ k] (f : F)
    (E : WeierstrassCurve.Affine ℚ) (a : ℕ → ℂ)
    (hcoeff : ∀ n : ℕ, (qExpansion Γ.strictWidthInfty f).coeff n = a n)
    (hE : ∀ s : ℂ, (k : ℝ) + 1 < s.re → HasSum (fun n : ℕ => a n / (n : ℂ) ^ s) (E.LSeries s))
    (hEd : DifferentiableOn ℂ E.LSeries {s : ℂ | 3 / 2 < s.re})
    (r : ℕ) (hord : meromorphicOrderAt (ModularForm.L hk f) 1 = r)
    (hrank : Module.finrank ℤ E.Point = r) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  have hbig : ∀ s : ℂ, (k : ℝ) + 1 < s.re → ModularForm.L hk f s = E.LSeries s := by
    intro s hs
    have H := ModularForm.hasSum_L hk f hs
    simp only [hcoeff] at H
    simp only [hw, Complex.ofReal_one, Complex.one_cpow, one_mul] at H
    exact H.unique (hE s hs)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
    have : (1 : ℤ) ≤ k := by omega
    exact_mod_cast this
  have hU : IsOpen {s : ℂ | (3 : ℝ) / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hpre : IsPreconnected {s : ℂ | (3 : ℝ) / 2 < s.re} := (convex_halfSpace_re_gt _).isPreconnected
  have hf : AnalyticOnNhd ℂ (ModularForm.L hk f) {s : ℂ | (3 : ℝ) / 2 < s.re} :=
    fun z _ => (CuspForm.differentiable_L hk f).analyticAt z
  have hg : AnalyticOnNhd ℂ E.LSeries {s : ℂ | (3 : ℝ) / 2 < s.re} := hEd.analyticOnNhd hU
  have hz0 : ((k : ℂ) + 2).re = (k : ℝ) + 2 := by simp
  have heq : ModularForm.L hk f =ᶠ[nhds ((k : ℂ) + 2)] E.LSeries := by
    have hopen : IsOpen {s : ℂ | (k : ℝ) + 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (show (k : ℝ) + 1 < ((k : ℂ) + 2).re by rw [hz0]; linarith)] with w hw'
    exact hbig w hw'
  have hmem : ((k : ℂ) + 2) ∈ {s : ℂ | (3 : ℝ) / 2 < s.re} := by
    show (3 : ℝ) / 2 < ((k : ℂ) + 2).re
    rw [hz0]; linarith
  refine weakBSD_of_cuspForm hk f E r ?_ hord hrank
  intro s hs
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hpre hmem heq hs

#print axioms weakBSD_of_cusp_coeff
