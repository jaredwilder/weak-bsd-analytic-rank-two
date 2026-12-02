

/-- RANK-ONE WEAK BSD ASSEMBLY, any curve W over ℚ: an entire factor Λ·G matching the L-series past Re s = 3/2, with
    Λ of analytic order exactly 1 at s = 1 and G(1) ≠ 0, and rank 1 ⇒ WeakBSD W. -/
theorem weakBSD_of_order_one (W : WeierstrassCurve ℚ) (Λ G : ℂ → ℂ)
    (hΛ : Differentiable ℂ Λ) (hG : Differentiable ℂ G)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → Λ s * G s = W.toAffine.LSeries s)
    (hord : meromorphicOrderAt Λ 1 = 1) (hG1 : G 1 ≠ 0)
    (hr : Module.finrank ℤ W.toAffine.Point = 1) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine := by
  refine ⟨fun s => Λ s * G s, ⟨fun z => ((hΛ.mul hG).analyticAt z).meromorphicAt, hmatch⟩, ?_⟩
  have hGo : meromorphicOrderAt G 1 = 0 :=
    meromorphicOrderAt_eq_zero_of_analytic (L := G) (hG.analyticAt 1) hG1
  have hmul : meromorphicOrderAt (fun s => Λ s * G s) 1 = meromorphicOrderAt Λ 1 + meromorphicOrderAt G 1 :=
    meromorphicOrderAt_mul (hΛ.analyticAt 1).meromorphicAt (hG.analyticAt 1).meromorphicAt
  rw [hmul, hord, hGo, hr]
  rfl

#print axioms weakBSD_of_order_one
