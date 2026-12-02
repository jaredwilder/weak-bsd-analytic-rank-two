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



theorem card_quartic_twist {K : Type*} [Field K] [Fintype K] [DecidableEq K] (A u : K) (hu : u ≠ 0) :
    (Finset.univ.filter (fun q : K × K => q.2 ^ 2 = q.1 ^ 3 + A * q.1)).card =
      (Finset.univ.filter (fun q : K × K => q.2 ^ 2 = q.1 ^ 3 + A * u ^ 4 * q.1)).card := by
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero _ hu
  have hu3 : u ^ 3 ≠ 0 := pow_ne_zero _ hu
  refine Finset.card_bij (fun q _ => (u ^ 2 * q.1, u ^ 3 * q.2)) ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    linear_combination u ^ 6 * hq
  · intro a _ b _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (mul_left_cancel₀ hu2 h.1) (mul_left_cancel₀ hu3 h.2)
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    refine ⟨(b.1 / u ^ 2, b.2 / u ^ 3), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [div_pow]
      field_simp
      linear_combination hb
    · ext
      · simp only; field_simp
      · simp only; field_simp

/-- (1+i)⁴ = -4 in any commutative ring with i² = -1. -/
theorem one_add_i_pow_four {R : Type*} [CommRing R] (i : R) (hi : i ^ 2 = -1) : (1 + i) ^ 4 = -4 := by
  linear_combination (i ^ 2 + 4 * i + 5) * hi


open Finset in
/-- affine count of y² = x³ + A x as a character sum (p odd). -/
theorem cnt_Ax (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (A : ZMod p) :
    ((univ.filter fun q : ZMod p × ZMod p => q.2 ^ 2 = q.1 ^ 3 + A * q.1).card : ℤ) =
      ∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 + A * x) + 1) := by
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  rw [card_filter, Fintype.sum_prod_type]
  push_cast
  refine sum_congr rfl fun x _ => ?_
  rw [← quadraticChar_card_sqrts hF (x ^ 3 + A * x), Set.toFinset_setOf]
  push_cast [card_filter]
  rfl

open Finset in
/-- p ≡ 3 mod 4: the character sum of x³ + A x vanishes for EVERY A (x ↦ -x, χ(-1) = -1). -/
theorem sum_chi_Ax_three (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) (A : ZMod p) :
    ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + A * x) = 0 := by
  have hp2 : p ≠ 2 := by omega
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have hneg : quadraticChar (ZMod p) (-1) = -1 := by
    rw [quadraticChar_neg_one hF, ZMod.card]
    exact ZMod.χ₄_nat_three_mod_four hp
  have h := Equiv.sum_comp (Equiv.neg (ZMod p)) (fun x => quadraticChar (ZMod p) (x ^ 3 + A * x))
  simp only [Equiv.neg_apply] at h
  have hx : ∀ x : ZMod p, quadraticChar (ZMod p) ((-x) ^ 3 + A * (-x)) =
      -quadraticChar (ZMod p) (x ^ 3 + A * x) := fun x => by
    rw [show (-x) ^ 3 + A * (-x) = (-1) * (x ^ 3 + A * x) by ring, map_mul, hneg, neg_one_mul]
  rw [Finset.sum_congr rfl (fun x _ => hx x), Finset.sum_neg_distrib] at h
  linarith

open Finset in
/-- GENERAL count equality for y² = x³ + A x vs y² = x³ + B x over F_p (p odd): either p ≡ 3 mod 4, or B = A u⁴. -/
theorem card_Ax_eq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (A B : ZMod p)
    (hAB : p % 4 = 3 ∨ ∃ u : ZMod p, u ≠ 0 ∧ B = A * u ^ 4) :
    (univ.filter fun q : ZMod p × ZMod p => q.2 ^ 2 = q.1 ^ 3 + A * q.1).card =
      (univ.filter fun q : ZMod p × ZMod p => q.2 ^ 2 = q.1 ^ 3 + B * q.1).card := by
  rcases hAB with h3 | ⟨u, hu, rfl⟩
  · have e : ((univ.filter fun q : ZMod p × ZMod p => q.2 ^ 2 = q.1 ^ 3 + A * q.1).card : ℤ) =
        (univ.filter fun q : ZMod p × ZMod p => q.2 ^ 2 = q.1 ^ 3 + B * q.1).card := by
      rw [cnt_Ax p hp2, cnt_Ax p hp2, sum_add_distrib, sum_add_distrib, sum_chi_Ax_three p h3,
        sum_chi_Ax_three p h3]
    exact_mod_cast e
  · exact card_quartic_twist A u hu

/-- 32a1 (y² = x³ + 4x) and 32a (y² = x³ - x) have the same affine count mod EVERY odd prime. -/
theorem card_32a1_eq_32a (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (Finset.univ.filter fun q : ZMod p × ZMod p => q.2 ^ 2 = q.1 ^ 3 + (-1) * q.1).card =
      (Finset.univ.filter fun q : ZMod p × ZMod p => q.2 ^ 2 = q.1 ^ 3 + 4 * q.1).card := by
  apply card_Ax_eq p hp2
  by_cases h3 : p % 4 = 3
  · exact Or.inl h3
  · right
    obtain ⟨i, hi⟩ := ZMod.exists_sq_eq_neg_one_iff.2 h3
    refine ⟨1 + i, ?_, ?_⟩
    · intro h0
      have : i = -1 := by linear_combination h0
      rw [this] at hi
      have h2 : (2 : ZMod p) = 0 := by linear_combination (-1) * hi
      have : (2 : ZMod p) ≠ 0 := by
        intro h
        have := (CharP.cast_eq_zero_iff (ZMod p) p 2).1 (by exact_mod_cast h)
        exact hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 this)
      exact this h2
    · have hi' : i ^ 2 = -1 := by rw [sq]; exact hi.symm
      linear_combination one_add_i_pow_four i hi'


/-! KBK process r3: RANK 0 of 32a1 (y² = x³ + 4x) from 32a's CLEAN rational-point classification through the
2-isogeny (x,y) ↦ (y²/(4x²), y(4-x²)/(8x²)) onto y² = x³ - x. -/
theorem W32a1_rat_points (x y : ℚ) (h : y ^ 2 = x ^ 3 + 4 * x) :
    (x = 0 ∧ y = 0) ∨ (x = 2 ∧ y = 4) ∨ (x = 2 ∧ y = -4) := by
  by_cases hx : x = 0
  · left
    subst hx
    refine ⟨rfl, ?_⟩
    have : y ^ 2 = 0 := by linear_combination h
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  · right
    have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
    have e1 : y ^ 2 / x ^ 2 / 4 = (x ^ 2 + 4) / (4 * x) := by
      rw [h]; field_simp
    have key : (y * (4 - x ^ 2) / x ^ 2 / 8) ^ 2 = (y ^ 2 / x ^ 2 / 4) ^ 3 - (y ^ 2 / x ^ 2 / 4) := by
      rw [e1]
      simp only [div_pow, mul_pow]
      rw [h]
      field_simp
      ring
    have hY := E32_rat_point_y_eq_zero _ _ key
    have hprod : y * (4 - x ^ 2) = 0 := by
      rcases div_eq_zero_iff.1 hY with h1 | h1
      · rcases div_eq_zero_iff.1 h1 with h2 | h2
        · exact h2
        · exact absurd h2 hx2
      · norm_num at h1
    rcases mul_eq_zero.1 hprod with hy | h4
    · exfalso
      subst hy
      have hx3 : x * (x ^ 2 + 4) = 0 := by linear_combination -h
      rcases mul_eq_zero.1 hx3 with h0 | h0
      · exact hx h0
      · nlinarith [sq_nonneg x]
    · have hx' : (x - 2) * (x + 2) = 0 := by linear_combination -h4
      rcases mul_eq_zero.1 hx' with h2 | h2
      · have hx2' : x = 2 := by linear_combination h2
        subst hx2'
        have hy' : (y - 4) * (y + 4) = 0 := by linear_combination h
        rcases mul_eq_zero.1 hy' with h5 | h5
        · left; exact ⟨rfl, by linear_combination h5⟩
        · right; exact ⟨rfl, by linear_combination h5⟩
      · exfalso
        have hxm : x = -2 := by linear_combination h2
        subst hxm
        nlinarith [sq_nonneg y]

namespace W32a1R
open WeierstrassCurve WeierstrassCurve.Affine

def E : WeierstrassCurve.Affine ℚ := (⟨0, 0, 0, 4, 0⟩ : WeierstrassCurve ℚ).toAffine

def S : Finset (Option (ℚ × ℚ)) := {none, some (0, 0), some (2, 4), some (2, -4)}

def g : E.Point → {o : Option (ℚ × ℚ) // o ∈ S}
  | .zero => ⟨none, by simp [S]⟩
  | @Point.some _ _ _ x y h => ⟨some (x, y), by
      have he := (WeierstrassCurve.Affine.equation_iff _ _).1 h.1
      simp [E] at he
      rcases W32a1_rat_points x y (by linear_combination he) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [S]⟩

theorem g_inj : Function.Injective g := by
  intro P Q hPQ
  rcases P with _ | ⟨x, y, h⟩ <;> rcases Q with _ | ⟨x', y', h'⟩
  · rfl
  · exact absurd (congrArg Subtype.val hPQ) (by simp [g])
  · exact absurd (congrArg Subtype.val hPQ) (by simp [g])
  · simp only [g, Subtype.mk.injEq, Option.some.injEq, Prod.mk.injEq] at hPQ
    obtain ⟨rfl, rfl⟩ := hPQ
    rfl

instance : Finite E.Point := Finite.of_injective g g_inj

theorem rank_zero : Module.finrank ℤ E.Point = 0 := by
  apply Module.finrank_eq_zero_of_rank_eq_zero
  rw [rank_eq_zero_iff]
  intro P
  refine ⟨(addOrderOf P : ℤ), ?_, ?_⟩
  · exact_mod_cast (addOrderOf_pos P).ne'
  · rw [natCast_zsmul]; exact addOrderOf_nsmul_eq_zero P
end W32a1R


/-- shift bound for a₄ = 4: v(x³ + 4x) ≤ 1 with v 4 ≤ 1 forces v x ≤ 1. -/
theorem val_le_one_of_cube_add4 {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) (h4 : v (4 : K) ≤ 1) {x : K} (h : v (x ^ 3 + 4 * x) ≤ 1) : v x ≤ 1 := by
  by_contra hx
  push_neg at hx
  have h13 : v x ^ 1 < v x ^ 3 := pow_lt_pow_right₀ hx (by norm_num)
  rw [pow_one] at h13
  have hlt : v (4 * x) < v (x ^ 3) := by
    rw [map_mul, map_pow]
    calc v 4 * v x ≤ 1 * v x := mul_le_mul' h4 le_rfl
      _ = v x := one_mul _
      _ < v x ^ 3 := h13
  have heq : v (x ^ 3 + 4 * x) = v (x ^ 3) := Valuation.map_add_eq_of_lt_left v hlt
  rw [heq, map_pow] at h
  exact absurd (lt_of_lt_of_le (lt_trans hx h13) h) (lt_irrefl 1)
