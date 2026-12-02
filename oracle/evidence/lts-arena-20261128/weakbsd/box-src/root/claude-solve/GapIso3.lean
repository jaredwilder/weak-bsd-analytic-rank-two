import Mathlib
import FormalConjectures.Millennium.BSD

/-!
# GAP-ISO volley 1 (/solve 2026-12-02, Claude Opus 5.5)

Target: `WeierstrassCurve.Affine.Rat.weakBSD` (all E over Q). GAP-ISO is a named piece of it:
weak BSD is invariant under a change of Weierstrass variables, so every curve already closed
(E5, E13, E29, E37, E53, E61, E32, 36a, 27a) closes on its whole isomorphism class.

Core local fact (Silverman VII.1.3(d)), here at EVERY prime including 2 and 3:
two minimal Weierstrass equations over a DVR differ by an INTEGRAL change of variables.
-/

namespace GapIso

open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum WeierstrassCurve

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

local notation "v" => valuation K (maximalIdeal R)

theorem v_int (x : R) : v (algebraMap R K x) ≤ 1 := valuation_le_one _ _

theorem v_a₁ (W : WeierstrassCurve K) [IsIntegral R W] : v W.a₁ ≤ 1 := by
  rw [← integralModel_a₁_eq R W]; exact v_int R _
theorem v_a₂ (W : WeierstrassCurve K) [IsIntegral R W] : v W.a₂ ≤ 1 := by
  rw [← integralModel_a₂_eq R W]; exact v_int R _
theorem v_a₃ (W : WeierstrassCurve K) [IsIntegral R W] : v W.a₃ ≤ 1 := by
  rw [← integralModel_a₃_eq R W]; exact v_int R _
theorem v_a₄ (W : WeierstrassCurve K) [IsIntegral R W] : v W.a₄ ≤ 1 := by
  rw [← integralModel_a₄_eq R W]; exact v_int R _
theorem v_a₆ (W : WeierstrassCurve K) [IsIntegral R W] : v W.a₆ ≤ 1 := by
  rw [← integralModel_a₆_eq R W]; exact v_int R _
theorem v_b₂ (W : WeierstrassCurve K) [IsIntegral R W] : v W.b₂ ≤ 1 := by
  rw [← integralModel_b₂_eq R W]; exact v_int R _
theorem v_b₄ (W : WeierstrassCurve K) [IsIntegral R W] : v W.b₄ ≤ 1 := by
  rw [← integralModel_b₄_eq R W]; exact v_int R _
theorem v_b₆ (W : WeierstrassCurve K) [IsIntegral R W] : v W.b₆ ≤ 1 := by
  rw [← integralModel_b₆_eq R W]; exact v_int R _
theorem v_b₈ (W : WeierstrassCurve K) [IsIntegral R W] : v W.b₈ ≤ 1 := by
  rw [← integralModel_b₈_eq R W]; exact v_int R _

theorem v_nat (n : ℕ) : v (n : K) ≤ 1 := by
  have : (n : K) = algebraMap R K (n : R) := by simp
  rw [this]; exact v_int R _

/-- In a DVR, 2 or 3 is a unit. -/
theorem v_two_or_three : v (2 : K) = 1 ∨ v (3 : K) = 1 := by
  by_contra h
  push_neg at h
  have h2 : v (2 : K) < 1 := lt_of_le_of_ne (by exact_mod_cast v_nat R (K := K) 2) h.1
  have h3 : v (3 : K) < 1 := lt_of_le_of_ne (by exact_mod_cast v_nat R (K := K) 3) h.2
  have h1 : v ((3 : K) - 2) < 1 :=
    lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h3 h2)
  norm_num at h1

/-- Monic quadratic with integral coefficients: integral root. -/
theorem v_le_one_of_quad {x c d : K} (hc : v c ≤ 1) (hd : v d ≤ 1)
    (h : x ^ 2 + c * x = d) : v x ≤ 1 := by
  by_contra hx
  push_neg at hx
  have hlow : v (c * x) < v (x ^ 2) := by
    rw [map_mul, map_pow]
    calc v c * v x ≤ 1 * v x := by gcongr
      _ = v x ^ 1 := by simp
      _ < v x ^ 2 := pow_lt_pow_right₀ hx (by norm_num)
  have := Valuation.map_add_eq_of_lt_left _ hlow
  rw [h, map_pow] at this
  have h1 : (1 : _) < v x ^ 2 := one_lt_pow₀ hx (by norm_num)
  rw [← this] at h1
  exact absurd hd (not_le.mpr h1)

/-- On both minimal models the discriminant valuations agree. -/
theorem valΔaux_le (W : WeierstrassCurve K) [hW : IsMinimal R W] (C : VariableChange K)
    [hC : IsIntegral R (C • W)] : valuation_Δ_aux R (C • W) ≤ valuation_Δ_aux R W := by
  have h := hW.val_Δ_maximal.2 (j := C) hC
  rcases le_total (valuation_Δ_aux R (C • W)) (valuation_Δ_aux R ((1 : VariableChange K) • W))
    with h' | h'
  · simpa using h'
  · simpa using h h'

theorem valΔaux_eq (W : WeierstrassCurve K) (C : VariableChange K)
    [IsMinimal R W] [IsMinimal R (C • W)] :
    valuation_Δ_aux R (C • W) = valuation_Δ_aux R W := by
  apply le_antisymm (valΔaux_le R W C)
  have hback : C⁻¹ • (C • W) = W := by rw [smul_smul, inv_mul_cancel, one_smul]
  haveI : IsIntegral R (C⁻¹ • (C • W)) := by rw [hback]; infer_instance
  have := valΔaux_le R (C • W) C⁻¹
  rwa [hback] at this

theorem v_u_eq_one (W : WeierstrassCurve K) [W.IsElliptic] (C : VariableChange K)
    [IsMinimal R W] [IsMinimal R (C • W)] : v (C.u : K) = 1 := by
  have h := congrArg Subtype.val (valΔaux_eq R W C)
  rw [valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral] at h
  have hΔ : v W.Δ ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact W.isUnit_Δ.ne_zero
  rw [variableChange_Δ, map_mul, map_pow, Units.val_inv_eq_inv_val, map_inv₀] at h
  have h12 : (v (C.u : K))⁻¹ ^ 12 = 1 := by
    have := mul_right_cancel₀ hΔ (h.trans (one_mul _).symm)
    exact this
  have h12' : (v (C.u : K)) ^ 12 = 1 := by
    rw [inv_pow] at h12; exact inv_eq_one.mp h12
  set w := v (C.u : K)
  rcases lt_trichotomy w 1 with hl | hl | hl
  · exact absurd h12' (ne_of_lt (pow_lt_one₀ zero_le' hl (by norm_num)))
  · exact hl
  · exact absurd h12' (ne_of_gt (one_lt_pow₀ hl (by norm_num)))


/-- dominant-term contradiction -/
theorem dom_contra {a b : K} {Wv : WithZero (Multiplicative ℤ)} (hlead : v a = Wv) (hlow : v b < Wv) (h1 : 1 < Wv)
    (hsum : v (a + b) ≤ 1) : False := by
  have := Valuation.map_add_eq_of_lt_left _ (hlow.trans_eq hlead.symm)
  rw [this, hlead] at hsum
  exact absurd hsum (not_le.mpr h1)

theorem v_two_le : v (2 : K) ≤ 1 := by exact_mod_cast v_nat R (K := K) 2
theorem v_three_le : v (3 : K) ≤ 1 := by exact_mod_cast v_nat R (K := K) 3

theorem key_b₆ (W : WeierstrassCurve K) (C : VariableChange K) :
    (2 : K) ^ 2 * C.r ^ 3 + (C.r ^ 2 * W.b₂ + 2 * C.r * W.b₄ + W.b₆) = (C.u : K) ^ 6 * (C • W).b₆ := by
  have hinv : (C.u : K) * ((C.u⁻¹ : Kˣ) : K) = 1 := by simp
  rw [variableChange_b₆]
  simp only [← mul_assoc, ← mul_pow, hinv, one_pow, one_mul]
  ring

theorem key_b₈ (W : WeierstrassCurve K) (C : VariableChange K) :
    (3 : K) * C.r ^ 4 + (C.r ^ 3 * W.b₂ + 3 * C.r ^ 2 * W.b₄ + 3 * C.r * W.b₆ + W.b₈) =
      (C.u : K) ^ 8 * (C • W).b₈ := by
  have hinv : (C.u : K) * ((C.u⁻¹ : Kˣ) : K) = 1 := by simp
  rw [variableChange_b₈]
  simp only [← mul_assoc, ← mul_pow, hinv, one_pow, one_mul]
  ring

theorem key_a₂ (W : WeierstrassCurve K) (C : VariableChange K) :
    C.s ^ 2 + W.a₁ * C.s = W.a₂ + 3 * C.r - (C.u : K) ^ 2 * (C • W).a₂ := by
  have hinv : (C.u : K) * ((C.u⁻¹ : Kˣ) : K) = 1 := by simp
  rw [variableChange_a₂]
  simp only [← mul_assoc, ← mul_pow, hinv, one_pow, one_mul]
  ring

theorem key_a₆ (W : WeierstrassCurve K) (C : VariableChange K) :
    C.t ^ 2 + (W.a₃ + C.r * W.a₁) * C.t =
      W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - (C.u : K) ^ 6 * (C • W).a₆ := by
  have hinv : (C.u : K) * ((C.u⁻¹ : Kˣ) : K) = 1 := by simp
  rw [variableChange_a₆]
  simp only [← mul_assoc, ← mul_pow, hinv, one_pow, one_mul]
  ring

/-- r is integral at EVERY prime (2 and 3 included): b₆ when 2 is a unit, b₈ when 3 is. -/
theorem v_r_le_one (W : WeierstrassCurve K) [W.IsElliptic] (C : VariableChange K)
    [IsMinimal R W] [IsMinimal R (C • W)] : v C.r ≤ 1 := by
  have hu := v_u_eq_one R W C
  by_contra hr
  push_neg at hr
  set w := v C.r with hw
  have h1w : (1 : WithZero (Multiplicative ℤ)) ≤ w := hr.le
  have hw1 : w ≤ w ^ 2 := by
    calc w = w ^ 1 := (pow_one w).symm
      _ ≤ w ^ 2 := pow_le_pow_right₀ h1w (by norm_num)
  have hw2 : w ^ 2 ≤ w ^ 3 := pow_le_pow_right₀ h1w (by norm_num)
  have h1w2 : (1 : WithZero (Multiplicative ℤ)) ≤ w ^ 2 := one_le_pow₀ h1w
  rcases v_two_or_three R (K := K) with h2 | h3
  · -- b₆ route
    have hsum : v ((2 : K) ^ 2 * C.r ^ 3 + (C.r ^ 2 * W.b₂ + 2 * C.r * W.b₄ + W.b₆)) ≤ 1 := by
      rw [key_b₆, map_mul, map_pow, hu, one_pow, one_mul]; exact v_b₆ R (C • W)
    refine dom_contra R (Wv := w ^ 3) ?_ ?_ (one_lt_pow₀ hr (by norm_num)) hsum
    · rw [map_mul, map_pow, map_pow, h2, one_pow, one_mul]
    · refine lt_of_le_of_lt ?_ (pow_lt_pow_right₀ hr (by norm_num : 2 < 3))
      refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans (max_le ?_ ?_)) ?_)
      · rw [map_mul, map_pow]
        calc w ^ 2 * v W.b₂ ≤ w ^ 2 * 1 := by gcongr; exact v_b₂ R W
          _ = w ^ 2 := mul_one _
      · rw [map_mul, map_mul]
        calc v 2 * w * v W.b₄ ≤ 1 * w * 1 := by
              gcongr
              · exact v_two_le R
              · exact v_b₄ R W
          _ ≤ w ^ 2 := by simpa using hw1
      · exact (v_b₆ R W).trans h1w2
  · -- b₈ route
    have hsum : v ((3 : K) * C.r ^ 4 +
        (C.r ^ 3 * W.b₂ + 3 * C.r ^ 2 * W.b₄ + 3 * C.r * W.b₆ + W.b₈)) ≤ 1 := by
      rw [key_b₈, map_mul, map_pow, hu, one_pow, one_mul]; exact v_b₈ R (C • W)
    have hw3 : w ^ 1 ≤ w ^ 3 := pow_le_pow_right₀ h1w (by norm_num)
    have h1w3 : (1 : WithZero (Multiplicative ℤ)) ≤ w ^ 3 := one_le_pow₀ h1w
    refine dom_contra R (Wv := w ^ 4) ?_ ?_ (one_lt_pow₀ hr (by norm_num)) hsum
    · rw [map_mul, map_pow, h3, one_mul]
    · refine lt_of_le_of_lt ?_ (pow_lt_pow_right₀ hr (by norm_num : 3 < 4))
      refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans (max_le
        ((Valuation.map_add _ _ _).trans (max_le ?_ ?_)) ?_)) ?_)
      · rw [map_mul, map_pow]
        calc w ^ 3 * v W.b₂ ≤ w ^ 3 * 1 := by gcongr; exact v_b₂ R W
          _ = w ^ 3 := mul_one _
      · rw [map_mul, map_mul, map_pow]
        calc v 3 * w ^ 2 * v W.b₄ ≤ 1 * w ^ 2 * 1 := by
              gcongr
              · exact v_three_le R
              · exact v_b₄ R W
          _ ≤ w ^ 3 := by simpa using hw2
      · rw [map_mul, map_mul]
        calc v 3 * w * v W.b₆ ≤ 1 * w * 1 := by
              gcongr
              · exact v_three_le R
              · exact v_b₆ R W
          _ ≤ w ^ 3 := by simpa using hw3
      · exact (v_b₈ R W).trans h1w3

theorem v_s_le_one (W : WeierstrassCurve K) [W.IsElliptic] (C : VariableChange K)
    [IsMinimal R W] [IsMinimal R (C • W)] : v C.s ≤ 1 := by
  have hu := v_u_eq_one R W C
  have hr := v_r_le_one R W C
  refine v_le_one_of_quad R (v_a₁ R W) ?_ (key_a₂ W C)
  refine (Valuation.map_sub _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans (max_le (v_a₂ R W) ?_)) ?_)
  · rw [map_mul]; exact mul_le_one' (v_three_le R) hr
  · rw [map_mul, map_pow, hu, one_pow, one_mul]; exact v_a₂ R (C • W)

theorem v_t_le_one (W : WeierstrassCurve K) [W.IsElliptic] (C : VariableChange K)
    [IsMinimal R W] [IsMinimal R (C • W)] : v C.t ≤ 1 := by
  have hu := v_u_eq_one R W C
  have hr := v_r_le_one R W C
  refine v_le_one_of_quad R ?_ ?_ (key_a₆ W C)
  · refine (Valuation.map_add _ _ _).trans (max_le (v_a₃ R W) ?_)
    rw [map_mul]; exact mul_le_one' hr (v_a₁ R W)
  · refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans (max_le
        ((Valuation.map_add _ _ _).trans (max_le (v_a₆ R W) ?_)) ?_)) ?_)
      · rw [map_mul]; exact mul_le_one' hr (v_a₄ R W)
      · rw [map_mul, map_pow]; exact mul_le_one' (pow_le_one₀ zero_le hr) (v_a₂ R W)
      · rw [map_pow]; exact pow_le_one₀ zero_le hr
    · rw [map_mul, map_pow, hu, one_pow, one_mul]; exact v_a₆ R (C • W)

theorem lift_of_v_le_one (x : K) (hx : v x ≤ 1) : ∃ r : R, algebraMap R K r = x :=
  exists_lift_of_le_one hx

theorem unit_lift_of_v_eq_one (x : K) (hx : v x = 1) : ∃ u : Rˣ, algebraMap R K u = x := by
  obtain ⟨r, hr⟩ := lift_of_v_le_one R x hx.le
  have hval : v (algebraMap R K r) = 1 := by rw [hr, hx]
  have hunit : IsUnit r := by
    by_contra hnu
    have hmem : r ∈ (maximalIdeal R).asIdeal := by
      simpa [maximalIdeal] using (IsLocalRing.mem_maximalIdeal r).2 hnu
    have := (valuation_lt_one_iff_mem (K := K) (maximalIdeal R) r).2 hmem
    rw [hval] at this
    exact lt_irrefl _ this
  exact ⟨hunit.unit, by simpa using hr⟩

/-- **Silverman VII.1.3(d), every prime.** Two minimal Weierstrass equations of an elliptic curve
over the fraction field of a DVR differ by an INTEGRAL change of variables. -/
theorem exists_integral_of_isMinimal (W : WeierstrassCurve K) [W.IsElliptic] (C : VariableChange K)
    [IsMinimal R W] [IsMinimal R (C • W)] :
    ∃ C' : VariableChange R, C'.map (algebraMap R K) = C := by
  obtain ⟨u', hu'⟩ := unit_lift_of_v_eq_one R (C.u : K) (v_u_eq_one R W C)
  obtain ⟨r', hr'⟩ := lift_of_v_le_one R C.r (v_r_le_one R W C)
  obtain ⟨s', hs'⟩ := lift_of_v_le_one R C.s (v_s_le_one R W C)
  obtain ⟨t', ht'⟩ := lift_of_v_le_one R C.t (v_t_le_one R W C)
  refine ⟨⟨u', r', s', t'⟩, ?_⟩
  ext
  · simp [VariableChange.map, hu']
  · simp [VariableChange.map, hr']
  · simp [VariableChange.map, hs']
  · simp [VariableChange.map, ht']

end GapIso

#print axioms GapIso.v_r_le_one
#print axioms GapIso.v_s_le_one
#print axioms GapIso.v_t_le_one
#print axioms GapIso.exists_integral_of_isMinimal

namespace GapIso

open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum WeierstrassCurve

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- GAP-ISO, L-side step 1: Mathlib's chosen minimal models of W and of C • W are related by an
INTEGRAL change of variables, at every prime. -/
theorem minimal_variableChange_integral (W : WeierstrassCurve K) [W.IsElliptic] (C : VariableChange K) :
    ∃ C' : VariableChange R, C'.map (algebraMap R K) • W.minimal R = (C • W).minimal R := by
  set D := (W.exists_isMinimal R).choose
  set E := ((C • W).exists_isMinimal R).choose
  have hW : W.minimal R = D • W := rfl
  have hCW : (C • W).minimal R = E • (C • W) := rfl
  have hX : (E * C * D⁻¹) • W.minimal R = (C • W).minimal R := by
    rw [hW, hCW, smul_smul, smul_smul, mul_assoc (E * C), inv_mul_cancel, mul_one]
  haveI : (W.minimal R).IsElliptic := by rw [hW]; infer_instance
  haveI : IsMinimal R ((E * C * D⁻¹) • W.minimal R) := by rw [hX]; infer_instance
  obtain ⟨C', hC'⟩ := exists_integral_of_isMinimal R (W.minimal R) (E * C * D⁻¹)
  exact ⟨C', by rw [hC', hX]⟩

end GapIso

#print axioms GapIso.minimal_variableChange_integral

/-- THE CLOSE ITSELF (OPEN: BSD rank equality for analytic rank >= 2 is the wall). -/
theorem close_shot : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  sorry
