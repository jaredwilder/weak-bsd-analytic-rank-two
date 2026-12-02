import FormalConjectures.Millennium.BSD
/-! /solve#3 step 5 (/jspace): ADDITIVE primes - the official local polynomial is 1 and the local power series is 1. -/
open Polynomial

theorem localPolynomial_additive (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K)
    (hg : ¬ WeierstrassCurve.HasGoodReduction R (WeierstrassCurve.minimal R W))
    (hs : ¬ WeierstrassCurve.HasSplitMultiplicativeReduction R (WeierstrassCurve.minimal R W))
    (hm : ¬ WeierstrassCurve.HasMultiplicativeReduction R (WeierstrassCurve.minimal R W)) :
    WeierstrassCurve.localPolynomial R W = 1 := by
  unfold WeierstrassCurve.localPolynomial
  rw [if_neg hg, if_neg hs, if_neg hm]

theorem localPowerSeries_additive (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K)
    (hg : ¬ WeierstrassCurve.HasGoodReduction R (WeierstrassCurve.minimal R W))
    (hs : ¬ WeierstrassCurve.HasSplitMultiplicativeReduction R (WeierstrassCurve.minimal R W))
    (hm : ¬ WeierstrassCurve.HasMultiplicativeReduction R (WeierstrassCurve.minimal R W)) :
    WeierstrassCurve.localPowerSeries R W = 1 := by
  unfold WeierstrassCurve.localPowerSeries
  rw [localPolynomial_additive R W hg hs hm, Polynomial.coe_one]
  have h := PowerSeries.mul_invOfUnit (1 : PowerSeries ℤ) 1 (by simp)
  rwa [one_mul] at h

#print axioms localPowerSeries_additive
