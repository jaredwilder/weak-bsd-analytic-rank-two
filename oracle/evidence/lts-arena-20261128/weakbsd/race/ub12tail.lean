
/-- /solve#5 step 12 (/thinkbigger): the E32 close spreads to EVERY curve over Q whose local minimal
models agree with E32's at every place and whose rank matches - no L-function analysis left. -/
theorem weakBSD_E32_of_minimal (E' : WeierstrassCurve.Affine ℚ)
    (h : ∀ p : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      WeierstrassCurve.minimal (p.adicCompletionIntegers ℚ) (E32R.E.baseChange (p.adicCompletion ℚ)) =
      WeierstrassCurve.minimal (p.adicCompletionIntegers ℚ) (E'.baseChange (p.adicCompletion ℚ)))
    (hr : Module.finrank ℤ E32R.E.Point = Module.finrank ℤ E'.Point) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E' :=
  weakBSD_E32_of_coeff E' (LFunction_congr_minimal _ _ h) hr

#print axioms weakBSD_E32_of_minimal
