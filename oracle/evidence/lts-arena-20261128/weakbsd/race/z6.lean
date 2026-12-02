import FormalConjectures.Millennium.BSD
/-! /solve#3 step 3 (/jspace): WALL A BRIDGE. The official local factor is (localPolynomial)⁻¹ as a power series.
Any sequence obeying the Hecke recursion S(k+2) = a S(k+1) - p S(k), S 0 = 1, S 1 = a is EXACTLY
the inverse of 1 - aT + pT². -/
open PowerSeries

theorem mul_eq_one_of_rec (a p : ℤ) (S : ℕ → ℤ) (h0 : S 0 = 1) (h1 : S 1 = a)
    (hr : ∀ k, S (k + 2) = a * S (k + 1) - p * S k) :
    (1 - C a * X + C p * X ^ 2) * PowerSeries.mk S = 1 := by
  ext n
  rcases n with _ | _ | n
  · simp [sub_mul, add_mul, mul_assoc, h0]
  · simp only [sub_mul, add_mul, one_mul, mul_assoc, map_add, map_sub, coeff_C_mul, coeff_mk,
      coeff_succ_X_mul, coeff_X_pow_mul', coeff_one]
    simp [h0, h1]
  · simp only [sub_mul, add_mul, one_mul, mul_assoc, map_add, map_sub, coeff_C_mul, coeff_mk,
      coeff_succ_X_mul, coeff_X_pow_mul', coeff_one]
    simp [hr n]

theorem inv_eq_of_rec (a p : ℤ) (S : ℕ → ℤ) (h0 : S 0 = 1) (h1 : S 1 = a)
    (hr : ∀ k, S (k + 2) = a * S (k + 1) - p * S k) (u : (PowerSeries ℤ)ˣ)
    (hu : (u : PowerSeries ℤ) = 1 - C a * X + C p * X ^ 2) :
    PowerSeries.mk S = ((u⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) := by
  have h := mul_eq_one_of_rec a p S h0 h1 hr
  rw [← hu] at h
  calc PowerSeries.mk S = ((u⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) * (u * PowerSeries.mk S) := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = _ := by rw [h, mul_one]

#print axioms mul_eq_one_of_rec
#print axioms inv_eq_of_rec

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
