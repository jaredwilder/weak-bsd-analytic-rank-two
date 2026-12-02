
/- /solve#3 step 2 (/jspace J3): the Gamma normalization family G_c(s) = e^{c s}/Γ(s) - every scale c
   (c = log(2π) - log(scale)) is entire with G_c(1) ≠ 0, so the close needs ONLY the matching identity. -/
noncomputable def Gnorm (c : ℂ) (s : ℂ) : ℂ := Complex.exp (c * s) * (Complex.Gamma s)⁻¹

theorem Gnorm_differentiable (c : ℂ) : Differentiable ℂ (Gnorm c) := by
  unfold Gnorm
  exact ((differentiable_id.const_mul c).cexp).mul Complex.differentiable_one_div_Gamma

theorem Gnorm_one_ne_zero (c : ℂ) : Gnorm c 1 ≠ 0 := by
  unfold Gnorm
  rw [Complex.Gamma_one, inv_one, mul_one]
  exact Complex.exp_ne_zero _

theorem E32_weakBSD_of_matching (c : ℂ)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → LambdaE32 s * Gnorm c s = E32R.E.LSeries s) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E32R.E :=
  E32_weakBSD_of_normalization (Gnorm_differentiable c) (Gnorm_one_ne_zero c) hmatch

#print axioms E32_weakBSD_of_matching
