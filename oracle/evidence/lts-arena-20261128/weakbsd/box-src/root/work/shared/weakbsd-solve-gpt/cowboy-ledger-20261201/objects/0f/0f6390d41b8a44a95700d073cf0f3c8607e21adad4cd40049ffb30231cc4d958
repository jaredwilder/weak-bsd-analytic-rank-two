
/-- Any curve with 32a's L-coefficients and rank satisfies weak BSD (transfer from the CLEAN E32 close). -/
theorem weakBSD_of_isogenous_to_E32 (W : WeierstrassCurve ℚ)
    (hL : ∀ n : ℕ, W.LFunction n = E32Q.LFunction n)
    (hr : Module.finrank ℤ W.toAffine.Point = Module.finrank ℤ E32R.E.Point) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine :=
  weakBSD_transfer E32Q W (fun n => (hL n).symm) hr.symm E32_weakBSD

#print axioms weakBSD_of_isogenous_to_E32
