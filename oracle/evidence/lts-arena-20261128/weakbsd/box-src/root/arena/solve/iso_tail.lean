
/-- Any curve with 36a1's L-coefficients and 36a1's rank satisfies weak BSD (via transfer from the CLEAN 36a1 close). -/
theorem weakBSD_of_isogenous_to_C36 (W : WeierstrassCurve ℚ)
    (hL : ∀ n : ℕ, W.LFunction n = C36Q.LFunction n)
    (hr : Module.finrank ℤ W.toAffine.Point = Module.finrank ℤ C36R.E.Point) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine :=
  weakBSD_transfer C36Q W (fun n => (hL n).symm) hr.symm C36_weakBSD

#print axioms weakBSD_of_isogenous_to_C36
