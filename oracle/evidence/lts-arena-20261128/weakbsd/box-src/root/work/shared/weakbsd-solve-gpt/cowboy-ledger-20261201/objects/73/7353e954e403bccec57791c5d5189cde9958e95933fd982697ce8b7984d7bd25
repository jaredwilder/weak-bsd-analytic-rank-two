import FormalConjectures.Millennium.BSD
/-! /solve#5 step 3 (/jspace, anomaly-led): WeakBSD transfers between curves sharing the L-series and
the rank (isogeny-class transport; one close covers a whole isogeny class once those two match). -/

theorem weakBSD_transfer (E E' : WeierstrassCurve.Affine ℚ)
    (hL : E.LSeries = E'.LSeries)
    (hr : Module.finrank ℤ E.Point = Module.finrank ℤ E'.Point)
    (h : WeierstrassCurve.Affine.NumberField.WeakBSD E) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E' := by
  obtain ⟨L, ⟨hm, hs⟩, ho⟩ := h
  refine ⟨L, ⟨hm, fun s hs' => (hs s hs').trans (by rw [hL])⟩, ?_⟩
  rw [ho, hr]

#print axioms weakBSD_transfer
