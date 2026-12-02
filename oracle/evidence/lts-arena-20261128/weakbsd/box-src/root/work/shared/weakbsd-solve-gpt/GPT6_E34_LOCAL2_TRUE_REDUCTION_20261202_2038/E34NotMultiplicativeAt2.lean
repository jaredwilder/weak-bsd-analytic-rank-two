import E34ActualEulerGoodPrimes
import FearlessSquarefreeCoeff
import Mathlib
/-!
Full actual E34 Q_2 minimal native model cannot be multiplicative:
the ORIGINAL genuine c4 valuation is 2^-6. Any variable change
shifts v(c4) by an integer multiple of 4. Thus it can NEVER become
unit. No need to know whether the raw model is minimal!
-/
namespace E34Local2
open WithZero IsDiscreteValuationRing WeierstrassCurve IsDedekindDomain NumberField IsLocalRing
set_option maxHeartbeats 1500000
noncomputable section

/-- Integer divisibility obstruction: v(u)^4 cannot equal 2^6. -/
theorem fourth_power_ne_exp_six (x: ℤᵐ⁰) : x^4 ≠ exp (6:ℤ) := by
  by_cases hx : x=0
  · subst x
    simpa using (WithZero.exp_ne_zero (a:=(6:ℤ))).symm
  · rw [←WithZero.exp_log hx, ←WithZero.exp_nsmul]
    intro h
    have hh := WithZero.exp_injective h
    simp at hh
    omega

/-- This is genuine Mathlib reduced model statement, *any* DVR,
assuming original c4 valuation exp(-6), no hidden minimality axiom. -/
theorem never_multiplicative_of_c4_val_six
  (R:Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K:Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  (W:WeierstrassCurve K)
  (hc:HeightOneSpectrum.valuation K (maximalIdeal R) W.c₄ = exp (-6:ℤ)) :
  ¬ (W.minimal R).HasMultiplicativeReduction R := by
  intro h
  have hw := h.multiplicativeReduction
  unfold WeierstrassCurve.minimal at hw
  rw [WeierstrassCurve.variableChange_c₄,map_mul,map_pow,hc] at hw
  set x := HeightOneSpectrum.valuation K (maximalIdeal R) ((W.exists_isMinimal R).choose.u⁻¹ : Kˣ)
  have he:exp (-6:ℤ)*exp (6:ℤ)=(1:ℤᵐ⁰) := by rw [←WithZero.exp_add]; simp
  have hx4:x^4=exp (6:ℤ) := by
    calc x^4 = x^4 * (exp (-6:ℤ)*exp (6:ℤ)) := by rw [he,mul_one]
     _ = (x^4 * exp (-6:ℤ))*exp (6:ℤ) := by rw [mul_assoc]
     _ = exp (6:ℤ) := by rw [hw,one_mul]
  exact fourth_power_ne_exp_six x hx4

#print axioms fourth_power_ne_exp_six
#print axioms never_multiplicative_of_c4_val_six
end
end E34Local2
