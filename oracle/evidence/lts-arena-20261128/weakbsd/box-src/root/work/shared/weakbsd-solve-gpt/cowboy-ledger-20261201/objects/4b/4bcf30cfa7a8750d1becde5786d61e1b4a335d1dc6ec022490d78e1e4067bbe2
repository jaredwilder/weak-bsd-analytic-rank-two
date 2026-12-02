
/- /solve#2 step 14: the r-valuation lemma for EVERY y² = x³ + a₄x with integral a₄ (E32's a₄ = -1 lifted).
With val_le_one_of_cube_add this opens the minimal-model count bridge at p = 3 for E_5 (a₄ = -25) and every E_n. -/
theorem val_le_one_of_cube_add' {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) {a r : K} (ha : v a ≤ 1) (h : v (r ^ 3 + a * r) ≤ 1) : v r ≤ 1 := by
  by_contra hr
  push_neg at hr
  have hlt : v (a * r) < v (r ^ 3) := by
    rw [map_mul, map_pow]
    calc v a * v r ≤ v r := mul_le_of_le_one_left' ha
      _ = v r ^ 1 := (pow_one _).symm
      _ < v r ^ 3 := pow_lt_pow_right₀ hr (by norm_num)
  rw [add_comm, Valuation.map_add_eq_of_lt_right v hlt, map_pow] at h
  have : (1 : Γ₀) < v r ^ 3 := one_lt_pow₀ hr (by norm_num)
  exact absurd h (not_le.mpr this)

namespace WeierstrassCurve
variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum
local notation "v" => valuation K (maximalIdeal R)

theorem valuation_r_le_one_a4 (W : WeierstrassCurve K) (C : VariableChange K)
    [IsIntegral R W] [IsIntegral R (C • W)] (ha1 : W.a₁ = 0) (ha2 : W.a₂ = 0) (ha3 : W.a₃ = 0)
    (ha4 : v W.a₄ ≤ 1) (ha6 : W.a₆ = 0)
    (hu : v (C.u : K) = 1) (h2 : v (2 : K) = 1) : v C.r ≤ 1 := by
  have ht := valuation_t_le_one_E32 R W C ha1 ha3 hu h2
  have key : C.r ^ 3 + W.a₄ * C.r = (C.u : K) ^ 6 * (C • W).a₆ + C.t ^ 2 := by
    rw [variableChange_a₆, ha1, ha2, ha3, ha6]
    have : (C.u : K) * ((C.u⁻¹ : Kˣ) : K) = 1 := by simp
    have h6 : ((C.u : K) * ((C.u⁻¹ : Kˣ) : K)) ^ 6 = 1 := by rw [this, one_pow]
    linear_combination (-(C.r ^ 3 + W.a₄ * C.r - C.t ^ 2)) * h6
  apply val_le_one_of_cube_add' v ha4
  rw [key]
  refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
  · rw [map_mul, map_pow, hu, one_pow, one_mul]
    rw [← integralModel_a₆_eq R (C • W)]; exact valuation_le_one _ _
  · rw [map_pow]; exact pow_le_one₀ zero_le' ht
end WeierstrassCurve
