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

end GapIso

#print axioms GapIso.v_two_or_three
#print axioms GapIso.v_le_one_of_quad
#print axioms GapIso.valΔaux_eq
#print axioms GapIso.v_u_eq_one

/-- THE CLOSE ITSELF, fired every round (OPEN: the BSD rank equality is the wall). -/
theorem close_shot : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  sorry
