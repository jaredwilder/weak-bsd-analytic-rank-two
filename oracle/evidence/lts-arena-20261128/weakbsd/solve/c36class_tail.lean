

/-- Affine transfer: weak BSD moves between any two curves with equal L-series and equal rank. -/
theorem weakBSD_transfer_aff (E E' : WeierstrassCurve.Affine ℚ)
    (hL : E.LSeries = E'.LSeries)
    (hr : Module.finrank ℤ E.Point = Module.finrank ℤ E'.Point)
    (h : WeierstrassCurve.Affine.NumberField.WeakBSD E) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E' := by
  obtain ⟨L, ⟨hm, hs⟩, ho⟩ := h
  refine ⟨L, ⟨hm, fun s hs' => (hs s hs').trans (by rw [hL])⟩, ?_⟩
  rw [ho, hr]

/-- THE 36a CLASS, any curve E' over ℚ: every curve with the L-series and rank of 36a satisfies weak BSD. -/
theorem weakBSD_of_36_class (E' : WeierstrassCurve.Affine ℚ)
    (hL : C36R.E.LSeries = E'.LSeries)
    (hr : Module.finrank ℤ C36R.E.Point = Module.finrank ℤ E'.Point) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E' :=
  weakBSD_transfer_aff C36R.E E' hL hr C36_weakBSD

#print axioms weakBSD_of_36_class
