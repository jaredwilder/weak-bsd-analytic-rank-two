import FormalConjectures.Millennium.BSD
import Mathlib
/-! Recurrences for the actual local elliptic reciprocal Euler polynomial. -/
namespace FearlessRecurrence
open PowerSeries WeierstrassCurve
open scoped Classical
set_option maxHeartbeats 1500000
theorem reciprocal_coefficients (F : PowerSeries ℤ) (a b : ℤ)
    (h : F * (1 - C a * X + C b * X^2) = 1) :
    F.coeff 0 = 1 ∧ F.coeff 1 = a ∧
      ∀ k : ℕ, F.coeff (k+2) = a * F.coeff (k+1) - b * F.coeff k := by
  have he : F - (F*C a)*X + (F*C b)*X^2 = 1 := by
    calc
      _ = F*(1-C a*X+C b*X^2) := by ring
      _ = _ := h
  have hz := congrArg (coeff (R := ℤ) 0) he
  have ho := congrArg (coeff (R := ℤ) 1) he
  have h0 : F.coeff 0 = 1 := by
    simpa [map_add,map_sub,pow_two,mul_assoc,← mul_assoc,coeff_zero_mul_X] using hz
  have h1 : F.coeff 1 = a := by
    have hX : coeff 1 ((F*C b)*X^2) = 0 := by
      rw [pow_two, ← mul_assoc, coeff_succ_mul_X,coeff_zero_mul_X]
    simp only [map_add,map_sub,coeff_succ_mul_X,coeff_mul_C,h0,hX,coeff_one] at ho
    norm_num at ho
    linarith
  refine ⟨h0,h1,fun k => ?_⟩
  have hk := congrArg (coeff (R := ℤ) (k+2)) he
  have hx : coeff (k+2) ((F*C a)*X) = F.coeff (k+1)*a := by
    rw [show k+2=k+1+1 by omega,coeff_succ_mul_X,coeff_mul_C]
  have hy : coeff (k+2) ((F*C b)*X^2) = F.coeff k*b := by
    rw [coeff_mul_X_pow,coeff_mul_C]
  simp only [map_add,map_sub,hx,hy,coeff_one,if_neg (show k+2 ≠ 0 by omega)] at hk
  linarith

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

noncomputable def localQuadratic (W : WeierstrassCurve K) : ℤ :=
  if (W.minimal R).HasGoodReduction R then Nat.card (IsLocalRing.ResidueField R) else 0
noncomputable def localTrace (W : WeierstrassCurve K) : ℤ :=
  if (W.minimal R).HasGoodReduction R then
    (Nat.card (IsLocalRing.ResidueField R):ℤ)+1-Nat.card ((W.minimal R).reduction R).toAffine.Point
  else if (W.minimal R).HasSplitMultiplicativeReduction R then 1
  else if (W.minimal R).HasMultiplicativeReduction R then -1 else 0

theorem actual_local_recurrence (W : WeierstrassCurve K) :
    let F := W.localPowerSeries R
    F.coeff 0 = 1 ∧ F.coeff 1 = localTrace R W ∧
      ∀ k : ℕ, F.coeff (k+2) = localTrace R W * F.coeff (k+1) -
        localQuadratic R W * F.coeff k := by
  classical
  have hpol : (W.localPolynomial R : PowerSeries ℤ) =
      1 - C (localTrace R W)*X + C (localQuadratic R W)*X^2 := by
    unfold WeierstrassCurve.localPolynomial localTrace localQuadratic
    split_ifs <;> push_cast <;> simp [Polynomial.coe_add,Polynomial.coe_sub,Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_X] <;> ring
  have hc : constantCoeff (W.localPolynomial R : PowerSeries ℤ) = 1 := by
    rw [hpol]; simp
  have hmul : W.localPowerSeries R * (W.localPolynomial R : PowerSeries ℤ) = 1 := by
    unfold WeierstrassCurve.localPowerSeries
    exact invOfUnit_mul _ _ hc
  rw [hpol] at hmul
  exact reciprocal_coefficients _ _ _ hmul

#print axioms reciprocal_coefficients
#print axioms actual_local_recurrence
end FearlessRecurrence
