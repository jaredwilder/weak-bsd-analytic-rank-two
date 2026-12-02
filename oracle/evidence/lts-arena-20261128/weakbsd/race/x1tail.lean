
/- /solve#3 step 1 (/impossible) CLOSE SHOT: WeakBSD for y² = x³ - x from ONE named wall -
   the normalized completed L-function Λ_E32 · G agrees with E.LSeries on Re s > 3/2. -/
theorem E32_weakBSD_of_normalization {G : ℂ → ℂ} (hG : Differentiable ℂ G) (hG1 : G 1 ≠ 0)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → LambdaE32 s * G s = E32R.E.LSeries s) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E32R.E := by
  have hd : Differentiable ℂ (fun s => LambdaE32 s * G s) := LambdaE32_differentiable.mul hG
  refine E32_weakBSD_of_analytic (fun s => LambdaE32 s * G s) ⟨?_, hmatch⟩
    (normalized_order_one (hG.analyticAt 1) hG1)
  intro z
  exact (hd.analyticAt z).meromorphicAt

#print axioms E32_weakBSD_of_normalization
