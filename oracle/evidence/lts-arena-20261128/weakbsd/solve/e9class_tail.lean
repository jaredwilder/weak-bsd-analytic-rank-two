

/-- THE E9 CLASS, any curve W over ℚ: every curve with the same L-coefficients as y^2 = x^3 - 9x and the same rank
    satisfies weak BSD - the close of y^2 = x^3 - 9x pushed to its whole L-function class through weakBSD_transfer. -/
theorem weakBSD_of_E9_class (W : WeierstrassCurve ℚ)
    (hL : ∀ n : ℕ, (⟨0, 0, 0, -9, 0⟩ : WeierstrassCurve ℚ).LFunction n = W.LFunction n)
    (hr : Module.finrank ℤ (⟨0, 0, 0, -9, 0⟩ : WeierstrassCurve ℚ).toAffine.Point =
      Module.finrank ℤ W.toAffine.Point) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine :=
  weakBSD_transfer _ W hL hr (E9_weakBSD_v4 _ rfl)

#print axioms weakBSD_of_E9_class
