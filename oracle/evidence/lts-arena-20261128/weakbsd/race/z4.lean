import FormalConjectures.Millennium.BSD
/-! /solve#3 step 4 (/thinkbigger): the OFFICIAL local polynomial at a good prime where #E(F_q) = q + 1
is exactly 1 + qT² (a_q = 0) - the inert-prime shape of y² = x³ - x. -/
open Polynomial

theorem localPolynomial_of_supersingular (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K)
    (hgood : WeierstrassCurve.HasGoodReduction R (WeierstrassCurve.minimal R W))
    (hcard : Nat.card (WeierstrassCurve.reduction R (WeierstrassCurve.minimal R W)).toAffine.Point
      = Nat.card (IsLocalRing.ResidueField R) + 1) :
    WeierstrassCurve.localPolynomial R W = 1 + C (Nat.card (IsLocalRing.ResidueField R) : ℤ) * X ^ 2 := by
  unfold WeierstrassCurve.localPolynomial
  rw [if_pos hgood, hcard]
  push_cast
  simp

#print axioms localPolynomial_of_supersingular
