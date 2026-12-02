
/-- RANK-0 CLOSE (any curve; every listed eta-quotient curve 11a, 14a, 15a, 20a, 24a, 27a, 32a, 36a has rank 0):
the order hypothesis becomes ONE nonvanishing value L f(1) ≠ 0 (a finite numerical certificate) plus rank 0. -/
theorem weakBSD_of_cusp_coeff_rank0 {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (hw : Γ.strictWidthInfty = 1) {k : ℤ} (hk : 0 < k) {F : Type*} [FunLike F ℍ ℂ] [CuspFormClass F Γ k]
    (f : F) (E : WeierstrassCurve.Affine ℚ) (a : ℕ → ℂ)
    (hcoeff : ∀ n : ℕ, (qExpansion Γ.strictWidthInfty f).coeff n = a n)
    (hE : ∀ s : ℂ, (k : ℝ) + 1 < s.re → HasSum (fun n : ℕ => a n / (n : ℂ) ^ s) (E.LSeries s))
    (hEd : DifferentiableOn ℂ E.LSeries {s : ℂ | 3 / 2 < s.re})
    (hL1 : ModularForm.L hk f 1 ≠ 0) (hrank : Module.finrank ℤ E.Point = 0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  have hd := (CuspForm.differentiable_L hk f).analyticAt 1
  have hord : meromorphicOrderAt (ModularForm.L hk f) 1 = ((0 : ℕ) : WithTop ℤ) := by
    rw [hd.meromorphicOrderAt_eq]
    simp [hd.analyticOrderAt_eq_zero.mpr hL1]
  exact weakBSD_of_cusp_coeff hw hk f E a hcoeff hE hEd 0 hord hrank

#print axioms weakBSD_of_cusp_coeff_rank0
