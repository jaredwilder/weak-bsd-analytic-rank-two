import Mathlib
/-! KBK process r5: 32a1 (y² = x³ + 4x) at the 2-adic place - NOT MULTIPLICATIVE. With v(c₄) = exp(-6)
(c₄ = -192 = -2⁶·3), a unit c₄' = u⁻⁴c₄ would force v(u⁻¹)⁴ = exp 6, impossible (4 ∤ 6). -/

open WithZero IsDedekindDomain IsDiscreteValuationRing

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

#print axioms not_hasMultiplicativeReduction_minimal_of_six
