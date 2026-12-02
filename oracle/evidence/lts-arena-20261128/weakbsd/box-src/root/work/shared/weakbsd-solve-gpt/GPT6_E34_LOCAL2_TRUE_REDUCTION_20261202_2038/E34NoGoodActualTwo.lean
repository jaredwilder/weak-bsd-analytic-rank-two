import E34DVRScaleBridge
import Mathlib
/-!
Genuine 2-adic E34 local model cannot have good reduction:
raw v2(Δ)=12; good model forces a u=2 downscale; actual native
Weierstrass coefficients cannot remain integral after ANY shifts.
Uses 100% previously kernel-proved arithmetic, no fake model.
-/
namespace E34Local2
open WithZero IsDiscreteValuationRing WeierstrassCurve IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField IsLocalRing
set_option maxHeartbeats 1500000
noncomputable section

variable (R:Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K:Type*} [Field K] [Algebra R K] [IsFractionRing R K]

private theorem actualE34_discriminant_val
  (h2:valuation K (maximalIdeal R) (2:K)=exp (-1:ℤ))
  (h17:valuation K (maximalIdeal R) (17:K)=1) :
  valuation K (maximalIdeal R) (E34K (K:=K)).Δ = exp (-12:ℤ) := by
  have he:(E34K (K:=K)).Δ=(2:K)^12*(17:K)^6 := by
    simp [E34K,WeierstrassCurve.Δ,WeierstrassCurve.b₂,
      WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
    ring
  rw [he,map_mul,map_pow,map_pow,h2,h17,one_pow,mul_one,←WithZero.exp_nsmul]
  norm_num

/-- Actual special E34 over *any* fraction field of 2-adic DVR
with v(2)=exp(-1) and v(17)=v(3)=1 has no good reduction
of the NATIVE Mathlib minimal model. Not just the raw equation. -/
theorem actual_E34_minimal_cannot_have_good_reduction
  (h2:valuation K (maximalIdeal R) (2:K)=exp (-1:ℤ))
  (h3:valuation K (maximalIdeal R) (3:K)=1)
  (h17:valuation K (maximalIdeal R) (17:K)=1):
  ¬ ((E34K (K:=K)).minimal R).HasGoodReduction R := by
  intro hgood
  let W:WeierstrassCurve K := E34K (K:=K)
  let C:WeierstrassCurve.VariableChange K := (W.exists_isMinimal R).choose
  have hw:valuation K (maximalIdeal R) W.Δ=exp (-12:ℤ) :=
    actualE34_discriminant_val R h2 h17
  have hunit:valuation K (maximalIdeal R) (C.u⁻¹:Kˣ)^12=exp (12:ℤ) := by
    have hΔ:=hgood.goodReduction
    change valuation K (maximalIdeal R) (C • W).Δ=1 at hΔ
    rw [WeierstrassCurve.variableChange_Δ,map_mul,map_pow,hw] at hΔ
    have hpair:exp (-12:ℤ)*exp (12:ℤ)=(1:ℤᵐ⁰) := by
      rw [←WithZero.exp_add]
      simp
    calc
      _ = valuation K (maximalIdeal R) (C.u⁻¹:Kˣ)^12 *
        (exp (-12:ℤ)*exp (12:ℤ)) := by rw [hpair,mul_one]
      _ = exp (12:ℤ) := by rw [←mul_assoc,hΔ,one_mul]
  have hu:valuation K (maximalIdeal R) (C.u⁻¹:Kˣ)=exp (1:ℤ) :=
    twelve_pow_eq_exp_twelve _ hunit
  have hint:WeierstrassCurve.IsIntegral R (C • W) := by
    change WeierstrassCurve.IsIntegral R (W.minimal R)
    infer_instance
  exact no_actual_E34_integral_change_with_scale_two R h2 h3 h17 C hu hint

#print axioms actual_E34_minimal_cannot_have_good_reduction
end
end E34Local2
