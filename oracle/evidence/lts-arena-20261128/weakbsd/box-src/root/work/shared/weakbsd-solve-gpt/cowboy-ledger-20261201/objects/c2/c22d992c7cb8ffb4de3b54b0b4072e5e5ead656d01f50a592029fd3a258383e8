import FormalConjectures.Millennium.BSD

/-- TRANSFER: weak BSD moves between any two curves with equal L-coefficients and equal rank. -/
theorem weakBSD_transfer (W W' : WeierstrassCurve ℚ)
    (hL : ∀ n : ℕ, W.LFunction n = W'.LFunction n)
    (hr : Module.finrank ℤ W.toAffine.Point = Module.finrank ℤ W'.toAffine.Point)
    (h : WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W'.toAffine := by
  obtain ⟨L, ⟨hm, hmatch⟩, hord⟩ := h
  refine ⟨L, ⟨hm, fun s hs => ?_⟩, ?_⟩
  · rw [hmatch s hs]
    unfold WeierstrassCurve.LSeries
    congr 1
    funext n
    show ((W.LFunction n : ℤ) : ℂ) = ((W'.LFunction n : ℤ) : ℂ)
    rw [hL n]
  · rw [hord, hr]

#print axioms weakBSD_transfer
