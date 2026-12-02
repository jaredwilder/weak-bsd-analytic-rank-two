import FormalConjectures.Millennium.BSD

/-! # First API for `WeierstrassCurve.LFunction` (Mathlib: AlgebraicGeometry/EllipticCurve/LFunction.lean)
Local Euler factor lemmas: good-reduction polynomial, first coefficient = q + 1 - #W~(k), value 1 at n = 1,
vanishing off powers of q. Consolidated from /solve weakBSD shots k7r1, js9, tb10, imp11. -/

open Polynomial Classical
open PowerSeries (invOfUnit constantCoeff)

namespace WeierstrassCurve

theorem localPolynomial_of_good (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K)
    (h : (W.minimal R).HasGoodReduction R) :
    W.localPolynomial R =
      1 - C ((Nat.card (IsLocalRing.ResidueField R) : ℤ) + 1
              - Nat.card ((W.minimal R).reduction R).toAffine.Point) * X
        + C (Nat.card (IsLocalRing.ResidueField R) : ℤ) * X ^ 2 := by
  unfold localPolynomial
  simp only [h, if_true]


theorem coeff_one_inv_quad (a q : ℤ) :
    PowerSeries.coeff 1 (invOfUnit ((1 : PowerSeries ℤ) - PowerSeries.C a * PowerSeries.X
      + PowerSeries.C q * PowerSeries.X ^ 2) 1) = a := by
  set f : PowerSeries ℤ := (1 : PowerSeries ℤ) - PowerSeries.C a * PowerSeries.X
      + PowerSeries.C q * PowerSeries.X ^ 2 with hf
  have hc : constantCoeff f = ((1 : ℤˣ) : ℤ) := by simp [hf]
  have h := PowerSeries.mul_invOfUnit f 1 hc
  set g := invOfUnit f 1
  have h0 := congrArg (PowerSeries.coeff 0) h
  have h1 := congrArg (PowerSeries.coeff 1) h
  simp only [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_cons, Finset.sum_singleton, Finset.sum_map] at h0 h1
  simp [hf, PowerSeries.coeff_one, PowerSeries.coeff_C_mul_X_pow] at h0 h1
  rw [h0, PowerSeries.coeff_mul_X_pow'] at h1
  simp at h1
  linarith

theorem coeff_one_inv_quad_poly (a q : ℤ) :
    PowerSeries.coeff 1 (invOfUnit (((1 : ℤ[X]) - Polynomial.C a * Polynomial.X
      + Polynomial.C q * Polynomial.X ^ 2 : ℤ[X]) : PowerSeries ℤ) 1) = a := by
  simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
    Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow]
  exact coeff_one_inv_quad a q

theorem localEulerFactor_apply_card_of_good (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) (h : (W.minimal R).HasGoodReduction R)
    (hq : 1 < Nat.card (IsLocalRing.ResidueField R)) :
    W.localEulerFactor R (Nat.card (IsLocalRing.ResidueField R)) =
      (Nat.card (IsLocalRing.ResidueField R) : ℤ) + 1
        - Nat.card ((W.minimal R).reduction R).toAffine.Point := by
  unfold localEulerFactor localPowerSeries
  have key := ArithmeticFunction.ofPowerSeries_apply_pow (R := ℤ) hq
    (invOfUnit (↑(W.localPolynomial R) : PowerSeries ℤ) 1) 1
  rw [pow_one] at key
  rw [key]
  unfold localPolynomial
  simp only [h, if_true]
  exact coeff_one_inv_quad_poly _ _


theorem localEulerFactor_apply_one (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) : W.localEulerFactor R 1 = 1 := by
  unfold localEulerFactor localPowerSeries
  rw [ArithmeticFunction.ofPowerSeries_apply_one]
  simp


theorem localEulerFactor_apply_of_not_pow (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) (hq : 1 < Nat.card (IsLocalRing.ResidueField R)) (n : ℕ)
    (hn : ¬ ∃ k, Nat.card (IsLocalRing.ResidueField R) ^ k = n) :
    W.localEulerFactor R n = 0 := by
  unfold localEulerFactor
  rw [ArithmeticFunction.ofPowerSeries_apply hq, Function.extend_apply' _ _ _ hn]
  rfl

end WeierstrassCurve
