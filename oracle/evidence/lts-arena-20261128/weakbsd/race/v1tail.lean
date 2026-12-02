
/-! /solve#2 step 16 (/thinkbigger): ORDER 0 AT s = 1 for the completed E32 L-function, and for any normalization
L = Λ·G with G analytic and nonzero at 1. -/
#check @AnalyticAt.meromorphicOrderAt_eq
#check @Complex.differentiable_one_div_Gamma

/-- order 0 for an analytic function that does not vanish at the point -/
theorem meromorphicOrderAt_eq_zero_of_analytic {L : ℂ → ℂ} {z : ℂ} (hL : AnalyticAt ℂ L z) (hz : L z ≠ 0) :
    meromorphicOrderAt L z = 0 := by
  first
  | exact (meromorphicOrderAt_eq_zero_iff hL.meromorphicAt).mpr hz
  | (rw [hL.meromorphicOrderAt_eq]; simp [hL.analyticOrderAt_eq_zero.mpr hz])

/-- the completed E32 L-function -/
noncomputable def LambdaE32 (s : ℂ) : ℂ :=
  (cmFEPair ((0 : ℝ) : UnitAddCircle) ((1 / 4 : ℝ) : UnitAddCircle)).Λ s
    + (cmFEPair ((1 / 2 : ℝ) : UnitAddCircle) ((-(1 / 4) : ℝ) : UnitAddCircle)).Λ s

theorem LambdaE32_differentiable : Differentiable ℂ LambdaE32 := fun s =>
  (cmFEPair_differentiable _ _ s).add (cmFEPair_differentiable _ _ s)

theorem LambdaE32_one_ne_zero : LambdaE32 1 ≠ 0 := by
  obtain ⟨h, hpos⟩ := Lambda_E32_one
  unfold LambdaE32; rw [h]
  exact_mod_cast hpos.ne'

/-- ORDER 0 at s = 1 for Λ_E32 -/
theorem LambdaE32_order_one : meromorphicOrderAt LambdaE32 1 = 0 :=
  meromorphicOrderAt_eq_zero_of_analytic (LambdaE32_differentiable.analyticAt 1) LambdaE32_one_ne_zero

/-- ORDER 0 at s = 1 for every normalization L = Λ_E32 · G with G analytic and nonzero at 1 -/
theorem normalized_order_one {G : ℂ → ℂ} (hG : AnalyticAt ℂ G 1) (hG1 : G 1 ≠ 0) :
    meromorphicOrderAt (fun s => LambdaE32 s * G s) 1 = 0 :=
  meromorphicOrderAt_eq_zero_of_analytic ((LambdaE32_differentiable.analyticAt 1).mul hG)
    (mul_ne_zero LambdaE32_one_ne_zero hG1)
