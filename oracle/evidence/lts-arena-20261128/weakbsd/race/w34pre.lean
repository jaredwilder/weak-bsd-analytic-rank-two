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


section isog
open Finset

theorem two_isog_charsum (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (a b : ZMod p) (hb : b ≠ 0) :
    ∑ x : ZMod p, quadraticChar (ZMod p) (x * (x ^ 2 + a * x + b)) =
      ∑ X : ZMod p, quadraticChar (ZMod p) (X * (X ^ 2 - 2 * a * X + a ^ 2 - 4 * b)) := by
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have := (CharP.cast_eq_zero_iff (ZMod p) p 2).1 (by exact_mod_cast h)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 this)
  set χ := quadraticChar (ZMod p) with hχ
  set T : ZMod p → ZMod p := fun x => x + a + b * x⁻¹ with hT
  set S := univ.filter (fun x : ZMod p => x ≠ 0) with hS
  -- step A: LHS = Σ_{x ≠ 0} χ (T x)
  have hA : ∑ x : ZMod p, χ (x * (x ^ 2 + a * x + b)) = ∑ x ∈ S, χ (T x) := by
    rw [hS, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x = 0
    · simp [hx, hχ]
    · rw [if_pos hx]
      have e : x * (x ^ 2 + a * x + b) = x ^ 2 * T x := by
        simp only [hT]; first | (field_simp; ring) | field_simp
      rw [e, map_mul, quadraticChar_sq_one' hx, one_mul]
  -- step C: fiber counts
  have hcount : ∀ X : ZMod p, ((S.filter fun x => T x = X).card : ℤ) = χ ((a - X) ^ 2 - 4 * b) + 1 := by
    intro X
    rw [← quadraticChar_card_sqrts hF ((a - X) ^ 2 - 4 * b), Set.toFinset_setOf]
    congr 1
    refine card_bij (fun x _ => 2 * x + (a - X)) ?_ ?_ ?_
    · intro x hx
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, hT] at hx ⊢
      obtain ⟨hx0, hxX⟩ := hx
      have : x ^ 2 + (a - X) * x + b = 0 := by
        have := congrArg (· * x) hxX
        field_simp at this
        linear_combination this
      linear_combination 4 * this
    · intro x _ y _ h
      have : 2 * (x - y) = 0 := by linear_combination h
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd h' h2
      · linear_combination h'
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      set x := (s - (a - X)) / 2 with hxdef
      have h2x : 2 * x = s - (a - X) := by rw [hxdef]; field_simp
      have h4 : (4 : ZMod p) ≠ 0 := by
        have := mul_ne_zero h2 h2; norm_num at this; exact this
      have hq : x ^ 2 + (a - X) * x + b = 0 := by
        have h4q : 4 * (x ^ 2 + (a - X) * x + b) = 0 := by
          linear_combination (2 * x + (s - (a - X)) + 2 * (a - X)) * h2x + hs
        exact (mul_eq_zero.1 h4q).resolve_left h4
      have hx0 : x ≠ 0 := by
        intro h0
        rw [h0] at hq
        exact hb (by linear_combination hq)
      refine ⟨x, ?_, ?_⟩
      · simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, hT]
        refine ⟨hx0, ?_⟩
        have hb' : b = -(x ^ 2) - (a - X) * x := by linear_combination hq
        rw [hb']
        field_simp
        ring
      · linear_combination h2x
  -- step D: assemble
  rw [hA, ← sum_fiberwise S T (fun x => χ (T x))]
  have hfib : ∀ X : ZMod p, ∑ x ∈ S.filter (fun x => T x = X), χ (T x) =
      (χ ((a - X) ^ 2 - 4 * b) + 1) * χ X := by
    intro X
    rw [sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.1 hx).2]), sum_const, nsmul_eq_mul, hcount X]
  rw [sum_congr rfl (fun X _ => hfib X)]
  simp only [add_mul, one_mul, sum_add_distrib]
  rw [quadraticChar_sum_zero hF, add_zero]
  refine sum_congr rfl fun X _ => ?_
  rw [← map_mul]
  congr 1
  ring

end isog

open Finset in
/-- x³ - 16x and x³ - x have the same character sum (X = 4t, χ(64) = 1). -/
theorem sum_chi_16 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ∑ X : ZMod p, quadraticChar (ZMod p) (X * (X ^ 2 - 16)) =
      ∑ t : ZMod p, quadraticChar (ZMod p) (t * (t ^ 2 - 1)) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have := (CharP.cast_eq_zero_iff (ZMod p) p 2).1 (by exact_mod_cast h)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 this)
  have h4 : (4 : ZMod p) ≠ 0 := by have := mul_ne_zero h2 h2; norm_num at this; exact this
  have h8 : (8 : ZMod p) ≠ 0 := by have := mul_ne_zero h4 h2; norm_num at this; exact this
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ (4 : ZMod p) h4)]
  refine sum_congr rfl fun t _ => ?_
  show quadraticChar (ZMod p) (4 * t * ((4 * t) ^ 2 - 16)) = _
  rw [show 4 * t * ((4 * t) ^ 2 - 16) = 8 ^ 2 * (t * (t ^ 2 - 1)) by ring, map_mul,
    quadraticChar_sq_one' h8, one_mul]

open Finset in
/-- 32a4 (y² = x³ - 11x + 14) and 32a3 (y² = x³ - 11x - 14) have 32a's character sum, for every odd p. -/
theorem sum_chi_32a34 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (e : ZMod p) (he : e = 1 ∨ e = -1) :
    ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + (-11) * x + 14 * e) =
      ∑ t : ZMod p, quadraticChar (ZMod p) (t * (t ^ 2 - 1)) := by
  have he2 : e ^ 2 = 1 := by rcases he with rfl | rfl <;> ring
  -- shift x = y + 2e: x³ - 11x + 14e = y(y² + 6e y + 1)
  rw [← Equiv.sum_comp (Equiv.addRight (2 * e))]
  have s1 : ∀ y : ZMod p, (y + 2 * e) ^ 3 + (-11) * (y + 2 * e) + 14 * e = y * (y ^ 2 + 6 * e * y + 1) := by
    intro y; rcases he with rfl | rfl <;> ring
  simp only [Equiv.coe_addRight, s1]
  rw [two_isog_charsum p hp2 (6 * e) 1 one_ne_zero]
  -- X(X² - 12eX + 32) with X = Z + 4e: Z(Z² - 16)
  rw [← Equiv.sum_comp (Equiv.addRight (4 * e))]
  have s2 : ∀ Z : ZMod p, (Z + 4 * e) * ((Z + 4 * e) ^ 2 - 2 * (6 * e) * (Z + 4 * e) + (6 * e) ^ 2 - 4 * 1) =
      Z * (Z ^ 2 - 16) := by
    intro Z; rcases he with rfl | rfl <;> ring
  simp only [Equiv.coe_addRight, s2]
  exact sum_chi_16 p hp2


/-! KBK process r12: RANK-0 point classification for 32a4 (y² = x³ - 11x + 14) and 32a3 (y² = x³ - 11x - 14),
through the 2-isogeny y(y² ± 6y + 1) -> X(X² ∓ 12X + 32) ≅ 32a and 32a's CLEAN classification. -/

theorem isog_core (e y Y : ℚ) (he : e = 1 ∨ e = -1) (hy : y ≠ 0)
    (h : Y ^ 2 = y * (y ^ 2 + 6 * e * y + 1)) : Y * (1 - y ^ 2) = 0 := by
  have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy
  have hX : Y ^ 2 / y ^ 2 = (y ^ 2 + 6 * e * y + 1) / y := by rw [h]; field_simp
  have key : (Y * (1 - y ^ 2) / y ^ 2 / 8) ^ 2 =
      ((Y ^ 2 / y ^ 2 - 4 * e) / 4) ^ 3 - (Y ^ 2 / y ^ 2 - 4 * e) / 4 := by
    rw [hX]
    simp only [div_pow, mul_pow]
    rw [h]
    field_simp
    rcases he with rfl | rfl <;> ring
  have hs := E32_rat_point_y_eq_zero _ _ key
  rcases div_eq_zero_iff.1 hs with h1 | h1
  · rcases div_eq_zero_iff.1 h1 with h2 | h2
    · exact h2
    · exact absurd h2 hy2
  · norm_num at h1

theorem rat_points_32a34 (e y Y : ℚ) (he : e = 1 ∨ e = -1)
    (h : Y ^ 2 = y * (y ^ 2 + 6 * e * y + 1)) :
    (y = 0 ∧ Y = 0) ∨ (e = 1 ∧ y = -1 ∧ (Y = 2 ∨ Y = -2)) := by
  by_cases hy : y = 0
  · left; refine ⟨hy, ?_⟩
    subst hy
    have : Y ^ 2 = 0 := by linear_combination h
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  · right
    rcases mul_eq_zero.1 (isog_core e y Y he hy h) with hY | hy1
    · exfalso
      subst hY
      have hq : y ^ 2 + 6 * e * y + 1 = 0 := by
        have : y * (y ^ 2 + 6 * e * y + 1) = 0 := by linear_combination -h
        exact (mul_eq_zero.1 this).resolve_left hy
      apply rat_sq_ne_two ((y + 3 * e) / 2)
      rcases he with rfl | rfl <;> linear_combination hq / 4
    · have hy' : (y - 1) * (y + 1) = 0 := by linear_combination -hy1
      rcases mul_eq_zero.1 hy' with h1 | h1
      · exfalso
        have hy1' : y = 1 := by linear_combination h1
        subst hy1'
        rcases he with rfl | rfl
        · exact rat_sq_ne_two (Y / 2) (by linear_combination h / 4)
        · nlinarith [sq_nonneg Y]
      · have hym : y = -1 := by linear_combination h1
        subst hym
        rcases he with rfl | rfl
        · refine ⟨rfl, rfl, ?_⟩
          have : (Y - 2) * (Y + 2) = 0 := by linear_combination h
          rcases mul_eq_zero.1 this with h2 | h2
          · left; linear_combination h2
          · right; linear_combination h2
        · exfalso; nlinarith [sq_nonneg Y]

/-- 32a4: the only affine rational points of y² = x³ - 11x + 14 are (2,0), (1,±2). -/
theorem rat_points_32a4 (x y : ℚ) (h : y ^ 2 = x ^ 3 - 11 * x + 14) :
    (x = 2 ∧ y = 0) ∨ (x = 1 ∧ (y = 2 ∨ y = -2)) := by
  rcases rat_points_32a34 1 (x - 2) y (Or.inl rfl) (by linear_combination h) with ⟨h1, h2⟩ | ⟨_, h1, h2⟩
  · left; exact ⟨by linear_combination h1, h2⟩
  · right; exact ⟨by linear_combination h1, h2⟩

/-- 32a3: the only affine rational point of y² = x³ - 11x - 14 is (-2,0). -/
theorem rat_points_32a3 (x y : ℚ) (h : y ^ 2 = x ^ 3 - 11 * x - 14) : x = -2 ∧ y = 0 := by
  rcases rat_points_32a34 (-1) (x + 2) y (Or.inr rfl) (by linear_combination h) with ⟨h1, h2⟩ | ⟨h1, _, _⟩
  · exact ⟨by linear_combination h1, h2⟩
  · norm_num at h1


/-- shift bound for a₄ = c: v(x³ + c x) ≤ 1 with v c ≤ 1 forces v x ≤ 1. -/
theorem val_le_one_of_cube_addc {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) {c : K} (hc : v c ≤ 1) {x : K} (h : v (x ^ 3 + c * x) ≤ 1) : v x ≤ 1 := by
  by_contra hx
  push_neg at hx
  have h13 : v x ^ 1 < v x ^ 3 := pow_lt_pow_right₀ hx (by norm_num)
  rw [pow_one] at h13
  have hlt : v (c * x) < v (x ^ 3) := by
    rw [map_mul, map_pow]
    calc v c * v x ≤ 1 * v x := mul_le_mul' hc le_rfl
      _ = v x := one_mul _
      _ < v x ^ 3 := h13
  have heq : v (x ^ 3 + c * x) = v (x ^ 3) := Valuation.map_add_eq_of_lt_left v hlt
  rw [heq, map_pow] at h
  exact absurd (lt_of_lt_of_le (lt_trans hx h13) h) (lt_irrefl 1)

open Finset in
theorem cnt_f (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (f : ZMod p → ZMod p) :
    ((univ.filter fun q : ZMod p × ZMod p => q.2 ^ 2 = f q.1).card : ℤ) =
      ∑ x : ZMod p, (quadraticChar (ZMod p) (f x) + 1) := by
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  rw [card_filter, Fintype.sum_prod_type]
  push_cast
  refine sum_congr rfl fun x _ => ?_
  rw [← quadraticChar_card_sqrts hF (f x), Set.toFinset_setOf]
  push_cast [card_filter]
  rfl
