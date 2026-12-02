import E34ActualTwistAnalyticAttack
import Mathlib
/-! DIRECT E34 analytic continuation attack: the literal 2-adic
local Euler factor of E34, not a surrogate polynomial. -/
namespace E34DirectAnalytic
open WithZero IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum
noncomputable section
set_option maxHeartbeats 1500000

variable (R:Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K:Type*} [Field K] [Algebra R K] [IsFractionRing R K]
private abbrev v : K → ℤᵐ⁰ := valuation K (maximalIdeal R)

theorem not_good_if_val12_6 (W:WeierstrassCurve K)
  (hΔ:v R W.Δ=exp (-12:ℤ)) (hc:v R W.c₄=exp (-6:ℤ)) :
  ¬ (W.minimal R).HasGoodReduction R := by
  intro hgood
  let C := (W.exists_isMinimal R).choose
  have hC : W.minimal R = C • W := rfl
  have hu : v R ((C.u⁻¹:Kˣ):K) ≠ 0 := by
    intro hz
    have he := hgood.goodReduction
    rw [hC,WeierstrassCurve.variableChange_Δ,map_mul,map_pow,hΔ,hz] at he
    simp at he
  have hpow : (v R ((C.u⁻¹:Kˣ):K))^12=exp (12:ℤ) := by
    have he := hgood.goodReduction
    rw [hC,WeierstrassCurve.variableChange_Δ,map_mul,map_pow,hΔ] at he
    have h12 : exp (-12:ℤ)*exp (12:ℤ)=(1:ℤᵐ⁰) := by
      rw [←WithZero.exp_add]
      simp
    calc
      _ = (v R ((C.u⁻¹:Kˣ):K))^12*(exp (-12:ℤ)*exp (12:ℤ)) := by rw [h12,mul_one]
      _ = exp (12:ℤ) := by rw [←mul_assoc,he,one_mul]
  have hx : v R ((C.u⁻¹:Kˣ):K)=exp (1:ℤ) := by
    have he := WithZero.exp_log hu
    rw [←he] at hpow
    rw [←WithZero.exp_nsmul] at hpow
    have he' := WithZero.exp_injective hpow
    have hlog : (v R ((C.u⁻¹:Kˣ):K)).log = 1 := by
      simp only [nsmul_eq_mul] at he'
      omega
    rw [←he,hlog]
  have hhc : v R (W.minimal R).c₄=exp (-2:ℤ) := by
    rw [hC,WeierstrassCurve.variableChange_c₄,map_mul,map_pow,hc,hx]
    rw [←WithZero.exp_nsmul,←WithZero.exp_add]
    norm_num
  have hle : v R (W.minimal R).c₄ ≤ 1 := by
    rw [←WeierstrassCurve.integralModel_c₄_eq R (W.minimal R)]
    exact valuation_le_one (maximalIdeal R) _
  rw [hhc] at hle
  have hnot : ¬ (exp (-2:ℤ) ≤ (1:ℤᵐ⁰)) := by
    rw [←WithZero.exp_zero]
    intro h
    have h' := (WithZero.exp_le_exp).mp h
    omega
  exact hnot hle

#print axioms not_good_if_val12_6
end
end E34DirectAnalytic
