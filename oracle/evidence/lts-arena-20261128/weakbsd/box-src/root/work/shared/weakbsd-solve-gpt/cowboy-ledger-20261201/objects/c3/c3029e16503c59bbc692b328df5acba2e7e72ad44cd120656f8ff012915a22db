import Mathlib

/-! /solve run 4 step 12 (/thinkbigger): the BAD-PRIME branch. Mathlib's localPolynomial is 1 at
additive reduction (neither good nor multiplicative), so the local Euler factor is zero on q^k, k ≥ 1:
a(2^k) = 0 for E32 at 2, the recursion with c = 0. -/

open PowerSeries (invOfUnit constantCoeff)

theorem WeierstrassCurve.localPolynomial_of_additive (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) (hg : ¬ (W.minimal R).HasGoodReduction R)
    (hm : ¬ (W.minimal R).HasMultiplicativeReduction R)
    (hs : ¬ (W.minimal R).HasSplitMultiplicativeReduction R) :
    W.localPolynomial R = 1 := by
  unfold WeierstrassCurve.localPolynomial
  simp [hg, hm, hs]

theorem WeierstrassCurve.localEulerFactor_ppow_of_additive (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) (hg : ¬ (W.minimal R).HasGoodReduction R)
    (hm : ¬ (W.minimal R).HasMultiplicativeReduction R)
    (hs : ¬ (W.minimal R).HasSplitMultiplicativeReduction R)
    (hq : 1 < Nat.card (IsLocalRing.ResidueField R)) (k : ℕ) (hk : 1 ≤ k) :
    W.localEulerFactor R (Nat.card (IsLocalRing.ResidueField R) ^ k) = 0 := by
  unfold WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries
  rw [ArithmeticFunction.ofPowerSeries_apply_pow hq,
    WeierstrassCurve.localPolynomial_of_additive R W hg hm hs]
  have : invOfUnit ((1 : Polynomial ℤ) : PowerSeries ℤ) 1 = 1 := by
    rw [Polynomial.coe_one]
    have h := PowerSeries.mul_invOfUnit (1 : PowerSeries ℤ) 1 (by simp)
    simpa using h
  rw [this, PowerSeries.coeff_one, if_neg (by omega)]
