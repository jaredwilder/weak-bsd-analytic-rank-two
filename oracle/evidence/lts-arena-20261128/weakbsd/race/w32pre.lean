open IsDedekindDomain IsDiscreteValuationRing
/-! KBK process r6: the KRAUS PARITY CORE at 2 (the not-good-at-2 input for 32a1). For any valuation v into
ℤᵐ⁰ with v 2 = exp(-1), v 3 = 1 and integral a₁..a₄, the c₄ = b₂² - 24 b₄ of the model can NOT have v = exp(-2):
that would force v(b₂) = exp(-1), but b₂ = a₁² + 4a₂ has v = 1 or v ≤ exp(-2). -/

open WithZero

lemma zm0_le_exp_neg_one_of_lt_one (x : ℤᵐ⁰) (h : x < 1) : x ≤ exp (-1 : ℤ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact zero_le'
  · rw [← WithZero.exp_log hx] at h ⊢
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h
    exact WithZero.exp_le_exp.2 (by omega)

lemma zm0_sq_eq (x : ℤᵐ⁰) (h : x ^ 2 = exp (-2 : ℤ)) : x = exp (-1 : ℤ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [zero_pow two_ne_zero] at h; exact absurd h.symm WithZero.exp_ne_zero
  · rw [← WithZero.exp_log hx] at h ⊢
    rw [← WithZero.exp_nsmul] at h
    have := WithZero.exp_injective h
    simp at this
    congr 1
    omega

theorem kraus_parity_core {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰)
    (h2 : v 2 = exp (-1 : ℤ)) (h3 : v 3 = 1) (a₁ a₂ a₃ a₄ : K)
    (h1 : v a₁ ≤ 1) (h2' : v a₂ ≤ 1) (h3' : v a₃ ≤ 1) (h4 : v a₄ ≤ 1)
    (hc : v ((a₁ ^ 2 + 4 * a₂) ^ 2 - 24 * (2 * a₄ + a₁ * a₃)) = exp (-2 : ℤ)) : False := by
  have v4 : v 4 = exp (-2 : ℤ) := by
    rw [show (4 : K) = 2 ^ 2 by norm_num, map_pow, h2, ← WithZero.exp_nsmul]; norm_num
  have v24 : v 24 = exp (-3 : ℤ) := by
    rw [show (24 : K) = 2 ^ 3 * 3 by norm_num, map_mul, map_pow, h2, h3, mul_one, ← WithZero.exp_nsmul]
    norm_num
  have hb4 : v (2 * a₄ + a₁ * a₃) ≤ 1 := by
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · rw [map_mul, h2]
      calc exp (-1 : ℤ) * v a₄ ≤ exp (-1 : ℤ) * 1 := mul_le_mul' le_rfl h4
        _ ≤ 1 := by rw [mul_one, ← WithZero.exp_zero]; exact WithZero.exp_le_exp.2 (by norm_num)
    · rw [map_mul]
      calc v a₁ * v a₃ ≤ 1 * 1 := mul_le_mul' h1 h3'
        _ = 1 := one_mul 1
  have h24 : v (24 * (2 * a₄ + a₁ * a₃)) < exp (-2 : ℤ) := by
    rw [map_mul, v24]
    calc exp (-3 : ℤ) * v (2 * a₄ + a₁ * a₃) ≤ exp (-3 : ℤ) * 1 := mul_le_mul' le_rfl hb4
      _ < exp (-2 : ℤ) := by rw [mul_one]; exact WithZero.exp_lt_exp.2 (by norm_num)
  set b₂ := a₁ ^ 2 + 4 * a₂ with hb₂
  have hsq : v (b₂ ^ 2) = exp (-2 : ℤ) := by
    have e : b₂ ^ 2 = (b₂ ^ 2 - 24 * (2 * a₄ + a₁ * a₃)) + 24 * (2 * a₄ + a₁ * a₃) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [hc]; exact h24), hc]
  have hb : v b₂ = exp (-1 : ℤ) := zm0_sq_eq _ (by rw [← map_pow]; exact hsq)
  have h4a : v (4 * a₂) ≤ exp (-2 : ℤ) := by
    rw [map_mul, v4]
    calc exp (-2 : ℤ) * v a₂ ≤ exp (-2 : ℤ) * 1 := mul_le_mul' le_rfl h2'
      _ = exp (-2 : ℤ) := mul_one _
  rcases eq_or_lt_of_le h1 with ha | ha
  · -- v a₁ = 1: v(b₂) = 1
    have hlt : v (4 * a₂) < v (a₁ ^ 2) := by
      rw [map_pow, ha, one_pow]
      exact lt_of_le_of_lt h4a (by rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 (by norm_num))
    have : v b₂ = 1 := by
      rw [hb₂, Valuation.map_add_eq_of_lt_left _ hlt, map_pow, ha, one_pow]
    rw [this] at hb
    have := congrArg WithZero.log hb
    simp at this
  · -- v a₁ < 1: v(b₂) ≤ exp(-2)
    have ha' := zm0_le_exp_neg_one_of_lt_one _ ha
    have hsq1 : v (a₁ ^ 2) ≤ exp (-2 : ℤ) := by
      rw [map_pow]
      calc v a₁ ^ 2 ≤ exp (-1 : ℤ) ^ 2 := pow_le_pow_left₀ zero_le' ha' 2
        _ = exp (-2 : ℤ) := by rw [← WithZero.exp_nsmul]; norm_num
    have : v b₂ ≤ exp (-2 : ℤ) := le_trans (Valuation.map_add _ _ _) (max_le hsq1 h4a)
    rw [hb] at this
    have := WithZero.exp_le_exp.1 this
    omega


section ns6
/-! KBK process r5: 32a1 (y² = x³ + 4x) at the 2-adic place - NOT MULTIPLICATIVE. With v(c₄) = exp(-6)
(c₄ = -192 = -2⁶·3), a unit c₄' = u⁻⁴c₄ would force v(u⁻¹)⁴ = exp 6, impossible (4 ∤ 6). -/


theorem pow4_ne_exp6 (x : ℤᵐ⁰) : x ^ 4 ≠ exp (6 : ℤ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using (WithZero.exp_ne_zero (a := (6 : ℤ))).symm
  · rw [← WithZero.exp_log hx, ← WithZero.exp_nsmul]
    intro h
    have := WithZero.exp_injective h
    simp at this
    omega

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- GENERAL: if v(c₄) = exp(-6) then NO model C•W has a unit c₄ (so none has multiplicative reduction). -/
theorem c4_variableChange_ne_one_of_six (W : WeierstrassCurve K)
    (hc : HeightOneSpectrum.valuation K (maximalIdeal R) W.c₄ = exp (-6 : ℤ))
    (C : WeierstrassCurve.VariableChange K) :
    HeightOneSpectrum.valuation K (maximalIdeal R) (C • W).c₄ ≠ 1 := by
  rw [WeierstrassCurve.variableChange_c₄, map_mul, map_pow, hc]
  intro h
  apply pow4_ne_exp6 (HeightOneSpectrum.valuation K (maximalIdeal R) (C.u⁻¹ : Kˣ))
  have h6 : exp (-6 : ℤ) * exp (6 : ℤ) = (1 : ℤᵐ⁰) := by
    rw [← WithZero.exp_add]; simp
  calc _ = HeightOneSpectrum.valuation K (maximalIdeal R) (C.u⁻¹ : Kˣ) ^ 4 *
        (exp (-6 : ℤ) * exp (6 : ℤ)) := by rw [h6, mul_one]
    _ = exp (6 : ℤ) := by rw [← mul_assoc, h, one_mul]

theorem not_hasMultiplicativeReduction_minimal_of_six (W : WeierstrassCurve K)
    (hc : HeightOneSpectrum.valuation K (maximalIdeal R) W.c₄ = exp (-6 : ℤ)) :
    ¬ (W.minimal R).HasMultiplicativeReduction R := by
  intro h
  exact c4_variableChange_ne_one_of_six R W hc _ h.multiplicativeReduction

end ns6

open IsDedekindDomain IsDiscreteValuationRing

section notgood
variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- NO integral model C•W with unit discriminant, when v(Δ) = exp(-12), v(c₄) = exp(-6), v 2 = exp(-1), v 3 = 1. -/
theorem no_good_model_of_12_6 (W : WeierstrassCurve K)
    (hΔ : HeightOneSpectrum.valuation K (maximalIdeal R) W.Δ = exp (-12 : ℤ))
    (hc : HeightOneSpectrum.valuation K (maximalIdeal R) W.c₄ = exp (-6 : ℤ))
    (h2 : HeightOneSpectrum.valuation K (maximalIdeal R) 2 = exp (-1 : ℤ))
    (h3 : HeightOneSpectrum.valuation K (maximalIdeal R) 3 = 1)
    (C : WeierstrassCurve.VariableChange K) (hI : WeierstrassCurve.IsIntegral R (C • W))
    (hg : HeightOneSpectrum.valuation K (maximalIdeal R) (C • W).Δ = 1) : False := by
  set v := HeightOneSpectrum.valuation K (maximalIdeal R) with hv
  set x := v (C.u⁻¹ : Kˣ) with hxdef
  have hx12 : x ^ 12 = exp (12 : ℤ) := by
    rw [WeierstrassCurve.variableChange_Δ, map_mul, map_pow, hΔ] at hg
    have e : exp (-12 : ℤ) * exp (12 : ℤ) = (1 : ℤᵐ⁰) := by rw [← WithZero.exp_add]; simp
    calc x ^ 12 = x ^ 12 * (exp (-12 : ℤ) * exp (12 : ℤ)) := by rw [e, mul_one]
      _ = exp (12 : ℤ) := by rw [← mul_assoc, hg, one_mul]
  have hx : x = exp (1 : ℤ) := by
    rcases eq_or_ne x 0 with h0 | h0
    · rw [h0, zero_pow (by norm_num)] at hx12; exact absurd hx12.symm WithZero.exp_ne_zero
    · rw [← WithZero.exp_log h0] at hx12 ⊢
      rw [← WithZero.exp_nsmul] at hx12
      have := WithZero.exp_injective hx12
      simp at this
      congr 1
  have hc' : v (C • W).c₄ = exp (-2 : ℤ) := by
    rw [WeierstrassCurve.variableChange_c₄, map_mul, map_pow, hc]
    show x ^ 4 * exp (-6 : ℤ) = exp (-2 : ℤ)
    rw [hx, ← WithZero.exp_nsmul, ← WithZero.exp_add]; norm_num
  obtain ⟨Wi, hWi⟩ := hI.integral
  have ha : ∀ r : R, v (algebraMap R K r) ≤ 1 := fun r => HeightOneSpectrum.valuation_le_one _ r
  have e1 : (C • W).a₁ = algebraMap R K Wi.a₁ := by rw [hWi]; rfl
  have e2 : (C • W).a₂ = algebraMap R K Wi.a₂ := by rw [hWi]; rfl
  have e3 : (C • W).a₃ = algebraMap R K Wi.a₃ := by rw [hWi]; rfl
  have e4 : (C • W).a₄ = algebraMap R K Wi.a₄ := by rw [hWi]; rfl
  exact kraus_parity_core v h2 h3 (C • W).a₁ (C • W).a₂ (C • W).a₃ (C • W).a₄
    (by rw [e1]; exact ha _) (by rw [e2]; exact ha _) (by rw [e3]; exact ha _) (by rw [e4]; exact ha _) hc'

/-- GENERAL: v(Δ) = exp(-12), v(c₄) = exp(-6) at a 2-adic place ⇒ Mathlib's minimal model is NOT good there. -/
theorem not_hasGoodReduction_minimal_of_12_6 (W : WeierstrassCurve K)
    (hΔ : HeightOneSpectrum.valuation K (maximalIdeal R) W.Δ = exp (-12 : ℤ))
    (hc : HeightOneSpectrum.valuation K (maximalIdeal R) W.c₄ = exp (-6 : ℤ))
    (h2 : HeightOneSpectrum.valuation K (maximalIdeal R) 2 = exp (-1 : ℤ))
    (h3 : HeightOneSpectrum.valuation K (maximalIdeal R) 3 = 1) :
    ¬ (W.minimal R).HasGoodReduction R := by
  intro h
  exact no_good_model_of_12_6 R W hΔ hc h2 h3 (W.exists_isMinimal R).choose
    (by exact (inferInstance : WeierstrassCurve.IsIntegral R (W.minimal R))) h.goodReduction
end notgood

