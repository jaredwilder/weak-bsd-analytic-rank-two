import FormalConjectures.Millennium.BSD
/-! /solve#5 step 10 (/thinkbigger): the L-function of ANY curve over ANY number field is a function of
its local minimal models alone - the universal model-invariance reduction. -/
open IsDedekindDomain

theorem localEulerFactor_congr_minimal (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (W W' : WeierstrassCurve K)
    (h : WeierstrassCurve.minimal R W = WeierstrassCurve.minimal R W') :
    WeierstrassCurve.localEulerFactor R W = WeierstrassCurve.localEulerFactor R W' := by
  unfold WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries
    WeierstrassCurve.localPolynomial
  congr!

theorem LFunction_congr_minimal {K : Type*} [Field K] [NumberField K] (W W' : WeierstrassCurve K)
    (h : ∀ p : HeightOneSpectrum (NumberField.RingOfIntegers K),
      WeierstrassCurve.minimal (p.adicCompletionIntegers K) (W.baseChange (p.adicCompletion K)) =
      WeierstrassCurve.minimal (p.adicCompletionIntegers K) (W'.baseChange (p.adicCompletion K))) :
    W.LFunction = W'.LFunction := by
  unfold WeierstrassCurve.LFunction
  congr 1
  funext p
  exact localEulerFactor_congr_minimal _ _ _ (h p)

#print axioms LFunction_congr_minimal
