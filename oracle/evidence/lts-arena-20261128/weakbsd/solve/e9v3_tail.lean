
theorem weakBSD_of_entire_ne' (W : WeierstrassCurve ℚ) (L : ℂ → ℂ) (hd : Differentiable ℂ L)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → L s = W.toAffine.LSeries s) (h1 : L 1 ≠ 0)
    (hr : Module.finrank ℤ W.toAffine.Point = 0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine := by
  refine ⟨L, ⟨fun z => (hd.analyticAt z).meromorphicAt, hmatch⟩, ?_⟩
  rw [meromorphicOrderAt_eq_zero_of_analytic (L := L) (hd.analyticAt 1) h1, hr]
  rfl

/-- THE FROZEN TARGET v3: weak BSD for y^2 = x^3 - 9x. Rank 0 CLEAN, normalized L CLEAN (agent).
    OPEN at exactly ONE gap: L(1) ≠ 0 for that L. -/
theorem E9_weakBSD_v3 (W : WeierstrassCurve ℚ) (hW : W = ⟨0, 0, 0, -9, 0⟩) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine := by
  subst hW
  obtain ⟨L, hd, hmatch⟩ := E9_LFunction_match
  have h1 : L 1 ≠ 0 := by
    sorry
  exact weakBSD_of_entire_ne' _ L hd hmatch h1 E9.E9_rank_zero

#print axioms E9_weakBSD_v3
