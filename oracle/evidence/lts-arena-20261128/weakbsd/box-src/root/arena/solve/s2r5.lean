import Mathlib

/-! /solve run 2 step 5 (/jspace) shot at the last link. If W and C • W both have discriminant valuation 1,
the scaling u of C has valuation 1: u is a unit of R, so C reduces mod the maximal ideal and the
point-count invariance (s2r4) applies to the reductions. Driven by Mathlib's `variableChange_Δ`. -/

namespace WeierstrassCurve

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

theorem valuation_u_eq_one_of_both_unit_disc (W : WeierstrassCurve K) (C : VariableChange K)
    (hW : valuation K (maximalIdeal R) W.Δ = 1)
    (hCW : valuation K (maximalIdeal R) (C • W).Δ = 1) :
    valuation K (maximalIdeal R) (C.u : K) = 1 := by
  rw [variableChange_Δ, map_mul, hW, mul_one, map_pow, Units.val_inv_eq_inv_val, map_inv₀] at hCW
  have h12 : (valuation K (maximalIdeal R) (C.u : K)) ^ 12 = 1 := by
    have := congrArg (·⁻¹) hCW
    simpa [inv_pow] using this
  set v := valuation K (maximalIdeal R) (C.u : K)
  rcases lt_trichotomy v 1 with h | h | h
  · exact absurd h12 (ne_of_lt (pow_lt_one₀ zero_le' h (by norm_num)))
  · exact h
  · exact absurd h12 (ne_of_gt (one_lt_pow₀ h (by norm_num)))
