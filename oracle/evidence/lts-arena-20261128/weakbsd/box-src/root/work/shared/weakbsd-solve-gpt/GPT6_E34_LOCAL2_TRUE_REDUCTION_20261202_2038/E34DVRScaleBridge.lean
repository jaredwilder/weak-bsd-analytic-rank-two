import E34ScaledChangeObstruction
import Mathlib
/-!
Bridges the true E34 2-adic coefficient change obstruction to
Mathlib's actual IsIntegral R (C • W) and IsMinimal native types.
The original W has y²=x³−1156x; all valuation inputs are for
actual DVR R and its fraction field K, not numerical surrogates.
-/
namespace E34Local2
open WithZero IsDiscreteValuationRing WeierstrassCurve IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField IsLocalRing
set_option maxHeartbeats 1500000
noncomputable section

private theorem scaled_val_bound {n:ℤ}{x:ℤᵐ⁰}
 (h:exp n * x ≤ 1) : x ≤ exp (-n) := by
  calc
    x = exp (-n) * (exp n * x) := by
      rw [←mul_assoc,←WithZero.exp_add]
      simp
    _ ≤ exp (-n)*1 := mul_le_mul (le_refl _) h zero_le zero_le
    _ = exp (-n) := by simp

theorem twelve_pow_eq_exp_twelve (x:ℤᵐ⁰)
 (h:x^12=exp (12:ℤ)) : x=exp (1:ℤ) := by
  have hx:x≠0 := by
    intro hx
    rw [hx] at h
    exact (WithZero.exp_ne_zero (a:=(12:ℤ))) h.symm
  rw [←WithZero.exp_log hx,←WithZero.exp_nsmul] at h
  have hh := WithZero.exp_injective h
  have he:log x=1 := by
    simp at hh
    omega
  calc x = exp (log x) := (WithZero.exp_log hx).symm
   _ = exp (1:ℤ) := by rw [he]

variable (R:Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K:Type*} [Field K] [Algebra R K] [IsFractionRing R K]

abbrev E34K : WeierstrassCurve K := ⟨0,0,0,-1156,0⟩

private theorem coeff_int_val_le (W:WeierstrassCurve K)
  (h:WeierstrassCurve.IsIntegral R W) :
  HeightOneSpectrum.valuation K (maximalIdeal R) W.a₁≤1 ∧
  HeightOneSpectrum.valuation K (maximalIdeal R) W.a₂≤1 ∧
  HeightOneSpectrum.valuation K (maximalIdeal R) W.a₃≤1 ∧
  HeightOneSpectrum.valuation K (maximalIdeal R) W.a₄≤1 := by
  letI : WeierstrassCurve.IsIntegral R W := h
  constructor
  · rw [←WeierstrassCurve.integralModel_a₁_eq R W]
    exact valuation_le_one (maximalIdeal R) (integralModel R W).a₁
  constructor
  · rw [←WeierstrassCurve.integralModel_a₂_eq R W]
    exact valuation_le_one (maximalIdeal R) (integralModel R W).a₂
  constructor
  · rw [←WeierstrassCurve.integralModel_a₃_eq R W]
    exact valuation_le_one (maximalIdeal R) (integralModel R W).a₃
  · rw [←WeierstrassCurve.integralModel_a₄_eq R W]
    exact valuation_le_one (maximalIdeal R) (integralModel R W).a₄

/-- The non-vacuous direct bridge: any genuinely integral 2-adic
change of the real E34 equation C • W cannot have u⁻¹ valuation
exp 1. This closes the missing minimality arithmetic obstruction,
quantifying over all real C.r,C.s,C.t in the actual field. -/
theorem no_actual_E34_integral_change_with_scale_two
  (h2:HeightOneSpectrum.valuation K (maximalIdeal R) (2:K)=exp (-1:ℤ))
  (h3:HeightOneSpectrum.valuation K (maximalIdeal R) (3:K)=1)
  (h17:HeightOneSpectrum.valuation K (maximalIdeal R) (17:K)=1)
  (C:WeierstrassCurve.VariableChange K)
  (hu:HeightOneSpectrum.valuation K (maximalIdeal R) (C.u⁻¹:Kˣ)=exp (1:ℤ)) :
  ¬ WeierstrassCurve.IsIntegral R (C • (E34K (K:=K))) := by
  intro hint
  let v := HeightOneSpectrum.valuation K (maximalIdeal R)
  obtain ⟨h1,h2',h3',h4'⟩ := coeff_int_val_le R (C • (E34K (K:=K))) hint
  have hs : v C.s≤1 := by
    have h := h1
    rw [WeierstrassCurve.variableChange_a₁] at h
    simp only [E34K,zero_add] at h
    rw [map_mul,map_mul,hu,h2] at h
    have hh : exp (1:ℤ)*(exp (-1:ℤ)*v C.s)=v C.s := by
      rw [←mul_assoc,←WithZero.exp_add]
      simp
    rwa [hh] at h
  have ht:v C.t≤exp (-2:ℤ) := by
    have h := h3'
    rw [WeierstrassCurve.variableChange_a₃] at h
    simp only [E34K,zero_add,mul_zero,zero_mul] at h
    rw [map_mul,map_pow,map_mul,hu,h2] at h
    have hh : (exp (1:ℤ))^3*(exp (-1:ℤ)*v C.t) = exp (2:ℤ)*v C.t := by
      rw [←WithZero.exp_nsmul,←mul_assoc,←WithZero.exp_add]
      norm_num
    rw [hh] at h
    exact scaled_val_bound h
  have ha2:v (3*C.r-C.s^2)≤exp (-2:ℤ) := by
    have h := h2'
    rw [WeierstrassCurve.variableChange_a₂] at h
    simp only [E34K,zero_sub,mul_zero,zero_add] at h
    rw [map_mul,map_pow,hu,←WithZero.exp_nsmul] at h
    norm_num at h
    exact scaled_val_bound h
  have ha4:v ((-1156:K)+3*C.r^2-2*C.s*C.t)≤exp (-4:ℤ) := by
    have h:=h4'
    rw [WeierstrassCurve.variableChange_a₄] at h
    simp only [E34K,zero_mul,mul_zero,zero_sub,sub_zero] at h
    rw [map_mul,map_pow,hu,←WithZero.exp_nsmul] at h
    norm_num at h
    exact scaled_val_bound h
  exact no_scaled_E34_integral_change_at_two v h2 h3 h17 C.r C.s C.t hs ht ha2 ha4

#print axioms no_actual_E34_integral_change_with_scale_two
end
end E34Local2
