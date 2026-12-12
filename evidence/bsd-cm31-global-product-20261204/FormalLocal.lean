import AllPrimes
namespace BSDExcept
open BSDLift WeierstrassCurve IsDedekindDomain Polynomial ArithmeticFunction
noncomputable section
set_option maxHeartbeats 6000000

def den (q:ℕ) (P:Polynomial ℤ) : ArithmeticFunction ℤ :=
  ofPowerSeries q (P:PowerSeries ℤ)

def fac (q:ℕ) (P:Polynomial ℤ) : ArithmeticFunction ℤ :=
  ofPowerSeries q ((P:PowerSeries ℤ).invOfUnit 1)

theorem den_mul (q:ℕ) (P Q:Polynomial ℤ) : den q (P*Q)=den q P*den q Q := by
  unfold den
  rw [Polynomial.coe_mul,map_mul]

theorem den_fac (q:ℕ) (P:Polynomial ℤ) (hP:P.coeff 0=1) :
    den q P*fac q P=1 := by
  unfold den fac
  rw [←map_mul,PowerSeries.mul_invOfUnit]
  · exact map_one _
  · simpa using hP

theorem den_comp_sq (q:ℕ) (P:Polynomial ℤ) :
    den (q*q) P=den q (P.comp (X^2)) := by
  unfold den
  rw [←pow_two,ofPowerSeries_pow q (by decide:(2:ℕ)≠0)]
  congr 1
  have hs : PowerSeries.HasSubst ((PowerSeries.X:PowerSeries ℤ)^2) := by
    apply PowerSeries.HasSubst.of_constantCoeff_zero
    change PowerSeries.constantCoeff ((PowerSeries.X:PowerSeries ℤ)^2)=0
    simp
  rw [PowerSeries.subst_coe hs]
  have he (Q:Polynomial ℤ) : (Polynomial.aeval (PowerSeries.X:PowerSeries ℤ)) Q=(Q:PowerSeries ℤ) := by
    have hsx : PowerSeries.HasSubst (PowerSeries.X:PowerSeries ℤ) := PowerSeries.HasSubst.X ()
    rw [←PowerSeries.subst_coe hsx]
    exact PowerSeries.X_subst _
  rw [←he (P.comp (X^2)),Polynomial.aeval_comp,map_pow,Polynomial.aeval_X]

theorem inv_unique {M:Type*} [CommMonoid M] {d f g:M} (hf:d*f=1) (hg:d*g=1) : f=g := by
  calc f=f*1 := (mul_one _).symm
    _=f*(d*g) := by rw [hg]
    _=g*(d*f) := by ac_rfl
    _=g := by rw [hf,mul_one]

theorem fac_split (q:ℕ) (P Q A B:Polynomial ℤ)
    (hP:P.coeff 0=1) (hQ:Q.coeff 0=1) (hA:A.coeff 0=1) (hB:B.coeff 0=1)
    (he:P*Q=A*B) :
    fac q P*fac q Q=fac q A*fac q B := by
  apply inv_unique (d:=den q (P*Q))
  · rw [den_mul,show den q P*den q Q*(fac q P*fac q Q)=(den q P*fac q P)*(den q Q*fac q Q) by ac_rfl,den_fac q P hP,den_fac q Q hQ,mul_one]
  · rw [he,den_mul,show den q A*den q B*(fac q A*fac q B)=(den q A*fac q A)*(den q B*fac q B) by ac_rfl,den_fac q A hA,den_fac q B hB,mul_one]

theorem fac_inert (q:ℕ) (P A B:Polynomial ℤ)
    (hP:P.coeff 0=1) (hA:A.coeff 0=1) (hB:B.coeff 0=1)
    (he:P.comp (X^2)=A*B) :
    fac (q*q) P=fac q A*fac q B := by
  apply inv_unique (d:=den (q*q) P)
  · exact den_fac _ _ hP
  · rw [den_comp_sq,he,den_mul,show den q A*den q B*(fac q A*fac q B)=(den q A*fac q A)*(den q B*fac q B) by ac_rfl,den_fac q A hA,den_fac q B hB,mul_one]

theorem fac_ram (q:ℕ) (P A B:Polynomial ℤ)
    (hP:P.coeff 0=1) (hA:A.coeff 0=1) (hB:B.coeff 0=1)
    (he:P=A*B) :
    fac q P=fac q A*fac q B := by
  apply inv_unique (d:=den q P)
  · exact den_fac _ _ hP
  · rw [he,den_mul,show den q A*den q B*(fac q A*fac q B)=(den q A*fac q A)*(den q B*fac q B) by ac_rfl,den_fac q A hA,den_fac q B hB,mul_one]

theorem local_coeff_zero {R:Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K:Type*} [Field K] [Algebra R K] [IsFractionRing R K] (W:WeierstrassCurve K) :
    (W.localPolynomial R).coeff 0=1 := by
  unfold WeierstrassCurve.localPolynomial
  split_ifs <;> simp [Polynomial.coeff_mul_X,Polynomial.coeff_mul_X_pow]

#print axioms den_comp_sq
#print axioms fac_split
#print axioms fac_inert
#print axioms fac_ram
#print axioms local_coeff_zero
end
end BSDExcept
