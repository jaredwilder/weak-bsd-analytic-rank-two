
/- /solve#4 step 18 (/thinkbigger): E32-SPECIALIZED INTEGRALITY - for a model with a1 = a2 = a3 = a6 = 0,
   a4 = -1 (y² = x³ - x), the shifts t and r of any change to another integral model with v(u) = 1 are
   integral using ONLY v(2) = 1 (no v(3): covers p = 3). -/
theorem val_le_one_of_cube_sub' {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) {x : K} (h : v (x ^ 3 - x) ≤ 1) : v x ≤ 1 := by
  by_contra hx
  push_neg at hx
  have h13 : v x ^ 1 < v x ^ 3 := pow_lt_pow_right₀ hx (by norm_num)
  rw [pow_one] at h13
  have hlt : v (-x) < v (x ^ 3) := by rwa [Valuation.map_neg, map_pow]
  have heq : v (x ^ 3 + -x) = v (x ^ 3) := Valuation.map_add_eq_of_lt_left v hlt
  rw [← sub_eq_add_neg, map_pow] at heq
  rw [heq] at h
  exact absurd (lt_of_lt_of_le (lt_trans hx h13) h) (lt_irrefl 1)

namespace WeierstrassCurve

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

local notation "v" => valuation K (maximalIdeal R)

theorem valuation_t_le_one_E32 (W : WeierstrassCurve K) (C : VariableChange K)
    [IsIntegral R W] [IsIntegral R (C • W)] (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0)
    (hu : v (C.u : K) = 1) (h2 : v (2 : K) = 1) : v C.t ≤ 1 := by
  have key : (2 : K) * C.t = (C.u : K) ^ 3 * (C • W).a₃ - W.a₃ - C.r * W.a₁ := by
    rw [variableChange_a₃]
    have : (C.u : K) * ((C.u⁻¹ : Kˣ) : K) = 1 := by simp
    linear_combination -(W.a₃ + C.r * W.a₁ + 2 * C.t) *
      (1 + (C.u : K) * ((C.u⁻¹ : Kˣ) : K) + ((C.u : K) * ((C.u⁻¹ : Kˣ) : K)) ^ 2) * this
  rw [ha1, ha3, mul_zero, sub_zero, sub_zero] at key
  have hle : v ((2 : K) * C.t) ≤ 1 := by
    rw [key, map_mul, map_pow, hu, one_pow, one_mul]; exact valuation_a₃_le_one R (C • W)
  rwa [map_mul, h2, one_mul] at hle

theorem valuation_r_le_one_E32 (W : WeierstrassCurve K) (C : VariableChange K)
    [IsIntegral R W] [IsIntegral R (C • W)] (ha1 : W.a₁ = 0) (ha2 : W.a₂ = 0) (ha3 : W.a₃ = 0)
    (ha4 : W.a₄ = -1) (ha6 : W.a₆ = 0)
    (hu : v (C.u : K) = 1) (h2 : v (2 : K) = 1) : v C.r ≤ 1 := by
  have ht := valuation_t_le_one_E32 R W C ha1 ha3 hu h2
  have key : C.r ^ 3 - C.r = (C.u : K) ^ 6 * (C • W).a₆ + C.t ^ 2 := by
    rw [variableChange_a₆, ha1, ha2, ha3, ha4, ha6]
    have : (C.u : K) * ((C.u⁻¹ : Kˣ) : K) = 1 := by simp
    have h6 : ((C.u : K) * ((C.u⁻¹ : Kˣ) : K)) ^ 6 = 1 := by rw [this, one_pow]
    linear_combination (-(C.r ^ 3 - C.r - C.t ^ 2)) * h6
  apply val_le_one_of_cube_sub' v
  rw [key]
  refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
  · rw [map_mul, map_pow, hu, one_pow, one_mul]
    rw [← integralModel_a₆_eq R (C • W)]; exact valuation_le_one _ _
  · rw [map_pow]; exact pow_le_one₀ zero_le' ht

end WeierstrassCurve

#print axioms WeierstrassCurve.valuation_r_le_one_E32
