
/-- GENERAL rank-0 close, any curve: an entire L matching the L-series on Re s > 3/2 with L 1 ≠ 0,
    plus rank 0, gives weak BSD. -/
theorem weakBSD_of_entire_ne (W : WeierstrassCurve ℚ) (L : ℂ → ℂ) (hd : Differentiable ℂ L)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → L s = W.toAffine.LSeries s) (h1 : L 1 ≠ 0)
    (hr : Module.finrank ℤ W.toAffine.Point = 0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine := by
  refine ⟨L, ⟨fun z => (hd.analyticAt z).meromorphicAt, hmatch⟩, ?_⟩
  rw [meromorphicOrderAt_eq_zero_of_analytic (L := L) (hd.analyticAt 1) h1, hr]
  rfl

def E9Q : WeierstrassCurve ℚ := ⟨0, 0, 0, -9, 0⟩

/-- THE FROZEN TARGET: weak BSD for y^2 = x^3 - 9x (n = 3, rank 0). OPEN at exactly three GAPs. -/
theorem E9_weakBSD : WeierstrassCurve.Affine.NumberField.WeakBSD E9Q.toAffine := by
  -- GAP-L: the twisted 32a completed L-function (blockLambda with χ_12 weights) and its normalization
  obtain ⟨L, hd, hmatch⟩ : ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      ∀ s : ℂ, 3 / 2 < s.re → L s = E9Q.toAffine.LSeries s := by
    sorry
  -- GAP-1: L(E_3, 1) ≠ 0 (certificate on the twisted kernel)
  have h1 : L 1 ≠ 0 := by
    sorry
  -- GAP-R: rank 0 (3 is not a congruent number)
  have hr : Module.finrank ℤ E9Q.toAffine.Point = 0 := by
    sorry
  exact weakBSD_of_entire_ne E9Q L hd hmatch h1 hr

#print axioms weakBSD_of_entire_ne
#print axioms E9_weakBSD
