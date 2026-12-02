

/-- Affine transfer: weak BSD moves between any two curves with equal L-series and equal rank. -/
theorem weakBSD_transfer_aff (E E' : WeierstrassCurve.Affine ℚ)
    (hL : E.LSeries = E'.LSeries)
    (hr : Module.finrank ℤ E.Point = Module.finrank ℤ E'.Point)
    (h : WeierstrassCurve.Affine.NumberField.WeakBSD E) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E' := by
  obtain ⟨L, ⟨hm, hs⟩, ho⟩ := h
  refine ⟨L, ⟨hm, fun s hs' => (hs s hs').trans (by rw [hL])⟩, ?_⟩
  rw [ho, hr]

/-- THE E9 L-SERIES CLASS, weakest hypothesis, any affine curve E' over ℚ: equal L-series to y^2 = x^3 - 9x and
    equal rank ⇒ WeakBSD E'. -/
theorem weakBSD_of_E9_class_aff (E' : WeierstrassCurve.Affine ℚ)
    (hL : (⟨0, 0, 0, -9, 0⟩ : WeierstrassCurve ℚ).toAffine.LSeries = E'.LSeries)
    (hr : Module.finrank ℤ (⟨0, 0, 0, -9, 0⟩ : WeierstrassCurve ℚ).toAffine.Point = Module.finrank ℤ E'.Point) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E' :=
  weakBSD_transfer_aff _ E' hL hr (E9_weakBSD_v4 _ rfl)

#print axioms weakBSD_of_E9_class_aff
