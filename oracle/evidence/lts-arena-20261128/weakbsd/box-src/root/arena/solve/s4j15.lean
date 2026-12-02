import Mathlib

/-! /solve run 4 step 15 (/jspace): wire the value-group core into Mathlib's reduction types.
If v(W.Δ) = exp(-6) (E32 at 2: Δ = 64 = 2⁶), NO model C•W has unit discriminant, so Mathlib's minimal
model never has good reduction there. -/

open WithZero IsDedekindDomain IsDiscreteValuationRing

theorem pow12_ne_exp6 (x : ℤᵐ⁰) : x ^ 12 ≠ exp (6 : ℤ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using (WithZero.exp_ne_zero (a := (6 : ℤ))).symm
  · rw [← WithZero.exp_log hx, ← WithZero.exp_nsmul]
    intro h
    have := WithZero.exp_injective h
    simp at this
    omega

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

theorem valuation_Δ_variableChange_ne_one (W : WeierstrassCurve K)
    (hW : HeightOneSpectrum.valuation K (maximalIdeal R) W.Δ = exp (-6 : ℤ))
    (C : WeierstrassCurve.VariableChange K) :
    HeightOneSpectrum.valuation K (maximalIdeal R) (C • W).Δ ≠ 1 := by
  rw [WeierstrassCurve.variableChange_Δ, map_mul, map_pow, hW]
  intro h
  apply pow12_ne_exp6 (HeightOneSpectrum.valuation K (maximalIdeal R) (C.u⁻¹ : Kˣ))
  have h6 : exp (-6 : ℤ) * exp (6 : ℤ) = (1 : ℤᵐ⁰) := by
    rw [← WithZero.exp_add]; simp
  calc _ = HeightOneSpectrum.valuation K (maximalIdeal R) (C.u⁻¹ : Kˣ) ^ 12 *
        (exp (-6 : ℤ) * exp (6 : ℤ)) := by rw [h6, mul_one]
    _ = exp (6 : ℤ) := by rw [← mul_assoc, h, one_mul]

theorem not_hasGoodReduction_minimal (W : WeierstrassCurve K)
    (hW : HeightOneSpectrum.valuation K (maximalIdeal R) W.Δ = exp (-6 : ℤ)) :
    ¬ (W.minimal R).HasGoodReduction R := by
  intro h
  exact valuation_Δ_variableChange_ne_one R W hW _ h.goodReduction
