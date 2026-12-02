import Mathlib

/-! /solve run 2, step 7 kbk rapid round 1: general integrality of the shift s between two integral models.
If W and C • W are both integral, v(u) = 1 and 2 is a unit (p odd), then v(s) ≤ 1.
Silverman VII.1.3(d), first coordinate, from Mathlib's `variableChange_a₁`. -/

namespace WeierstrassCurve

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

local notation "v" => valuation K (maximalIdeal R)

theorem valuation_a₁_le_one (W : WeierstrassCurve K) [IsIntegral R W] : v W.a₁ ≤ 1 := by
  rw [← integralModel_a₁_eq R W]
  exact valuation_le_one _ _

theorem valuation_s_le_one (W : WeierstrassCurve K) (C : VariableChange K)
    [IsIntegral R W] [IsIntegral R (C • W)]
    (hu : v (C.u : K) = 1) (h2 : v (2 : K) = 1) : v C.s ≤ 1 := by
  have key : (2 : K) * C.s = (C.u : K) * (C • W).a₁ - W.a₁ := by
    rw [variableChange_a₁]
    have : (C.u : K) * ((C.u⁻¹ : Kˣ) : K) = 1 := by simp
    linear_combination -(W.a₁ + 2 * C.s) * this
  have hle : v ((2 : K) * C.s) ≤ 1 := by
    rw [key]
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ (valuation_a₁_le_one R W))
    rw [map_mul, hu, one_mul]
    exact valuation_a₁_le_one R (C • W)
  rwa [map_mul, h2, one_mul] at hle


theorem valuation_a₂_le_one (W : WeierstrassCurve K) [IsIntegral R W] : v W.a₂ ≤ 1 := by
  rw [← integralModel_a₂_eq R W]; exact valuation_le_one _ _

theorem valuation_a₃_le_one (W : WeierstrassCurve K) [IsIntegral R W] : v W.a₃ ≤ 1 := by
  rw [← integralModel_a₃_eq R W]; exact valuation_le_one _ _

theorem valuation_r_le_one (W : WeierstrassCurve K) (C : VariableChange K)
    [IsIntegral R W] [IsIntegral R (C • W)]
    (hu : v (C.u : K) = 1) (h2 : v (2 : K) = 1) (h3 : v (3 : K) = 1) : v C.r ≤ 1 := by
  have hs := valuation_s_le_one R W C hu h2
  have key : (3 : K) * C.r = (C.u : K) ^ 2 * (C • W).a₂ - W.a₂ + C.s * W.a₁ + C.s ^ 2 := by
    rw [variableChange_a₂]
    have : (C.u : K) * ((C.u⁻¹ : Kˣ) : K) = 1 := by simp
    linear_combination -(W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) * (1 + (C.u : K) * ((C.u⁻¹ : Kˣ) : K)) * this
  have hle : v ((3 : K) * C.r) ≤ 1 := by
    rw [key]
    have hA : v ((C.u : K) ^ 2 * (C • W).a₂) ≤ 1 := by
      rw [map_mul, map_pow, hu, one_pow, one_mul]; exact valuation_a₂_le_one R (C • W)
    have hB : v (W.a₂) ≤ 1 := valuation_a₂_le_one R W
    have hC : v (C.s * W.a₁) ≤ 1 := by
      rw [map_mul]; exact mul_le_one' hs (valuation_a₁_le_one R W)
    have hD : v (C.s ^ 2) ≤ 1 := by rw [map_pow]; exact pow_le_one₀ zero_le' hs
    refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans
      (max_le ((Valuation.map_sub _ _ _).trans (max_le hA hB)) hC)) hD)
  rwa [map_mul, h3, one_mul] at hle

theorem valuation_t_le_one (W : WeierstrassCurve K) (C : VariableChange K)
    [IsIntegral R W] [IsIntegral R (C • W)]
    (hu : v (C.u : K) = 1) (h2 : v (2 : K) = 1) (h3 : v (3 : K) = 1) : v C.t ≤ 1 := by
  have hr := valuation_r_le_one R W C hu h2 h3
  have key : (2 : K) * C.t = (C.u : K) ^ 3 * (C • W).a₃ - W.a₃ - C.r * W.a₁ := by
    rw [variableChange_a₃]
    have : (C.u : K) * ((C.u⁻¹ : Kˣ) : K) = 1 := by simp
    linear_combination -(W.a₃ + C.r * W.a₁ + 2 * C.t) *
      (1 + (C.u : K) * ((C.u⁻¹ : Kˣ) : K) + ((C.u : K) * ((C.u⁻¹ : Kˣ) : K)) ^ 2) * this
  have hle : v ((2 : K) * C.t) ≤ 1 := by
    rw [key]
    have hA : v ((C.u : K) ^ 3 * (C • W).a₃) ≤ 1 := by
      rw [map_mul, map_pow, hu, one_pow, one_mul]; exact valuation_a₃_le_one R (C • W)
    have hC : v (C.r * W.a₁) ≤ 1 := by
      rw [map_mul]; exact mul_le_one' hr (valuation_a₁_le_one R W)
    exact (Valuation.map_sub _ _ _).trans (max_le ((Valuation.map_sub _ _ _).trans
      (max_le hA (valuation_a₃_le_one R W))) hC)
  rwa [map_mul, h2, one_mul] at hle

end WeierstrassCurve
