
/- /solve#3 step 6 (/thinkbigger): UNIVERSAL GOOD-PRIME BRIDGE - the official local power series equals
   ANY sequence obeying the Hecke recursion with a = q + 1 - #E(F_q). -/
theorem localPowerSeries_eq_of_rec (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K)
    (hgood : WeierstrassCurve.HasGoodReduction R (WeierstrassCurve.minimal R W))
    (S : ℕ → ℤ) (h0 : S 0 = 1)
    (h1 : S 1 = (Nat.card (IsLocalRing.ResidueField R) : ℤ) + 1 -
      Nat.card (WeierstrassCurve.reduction R (WeierstrassCurve.minimal R W)).toAffine.Point)
    (hr : ∀ k, S (k + 2) = S 1 * S (k + 1) - (Nat.card (IsLocalRing.ResidueField R) : ℤ) * S k) :
    WeierstrassCurve.localPowerSeries R W = PowerSeries.mk S := by
  set q : ℤ := (Nat.card (IsLocalRing.ResidueField R) : ℤ)
  set a : ℤ := S 1
  have hpoly : ((WeierstrassCurve.localPolynomial R W : Polynomial ℤ) : PowerSeries ℤ)
      = 1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2 := by
    unfold WeierstrassCurve.localPolynomial
    rw [if_pos hgood]
    simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_X, Polynomial.coe_pow, Polynomial.coe_one]
    rw [h1]
  have hm := mul_eq_one_of_rec a q S h0 rfl hr
  unfold WeierstrassCurve.localPowerSeries
  rw [← hpoly] at hm
  have hc : PowerSeries.constantCoeff
      ((WeierstrassCurve.localPolynomial R W : Polynomial ℤ) : PowerSeries ℤ) = 1 := by
    rw [hpoly]; simp
  have hinv := PowerSeries.mul_invOfUnit
    ((WeierstrassCurve.localPolynomial R W : Polynomial ℤ) : PowerSeries ℤ) 1 (by rw [hc]; rfl)
  calc ((WeierstrassCurve.localPolynomial R W : Polynomial ℤ) : PowerSeries ℤ).invOfUnit 1
      = PowerSeries.mk S * (((WeierstrassCurve.localPolynomial R W : Polynomial ℤ) : PowerSeries ℤ) *
          ((WeierstrassCurve.localPolynomial R W : Polynomial ℤ) : PowerSeries ℤ).invOfUnit 1) := by
        rw [← mul_assoc, mul_comm (PowerSeries.mk S), hm, one_mul]
    _ = PowerSeries.mk S := by rw [hinv, mul_one]

#print axioms localPowerSeries_eq_of_rec
