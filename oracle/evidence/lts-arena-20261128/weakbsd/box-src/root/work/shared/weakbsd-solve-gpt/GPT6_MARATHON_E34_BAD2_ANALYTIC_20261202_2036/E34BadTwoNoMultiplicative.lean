import E34ActualBad17
import FearlessSquarefreeCoeff
import Mathlib
/-! DIRECT E34 Hasse-Weil BAD PRIME 2 WALL. Prove no multiplicative
reduction at 2 in ANY minimal transformed model, using the actual
valuations of the native E34 c4 invariant, not a surrogate model.
Crucial observation: `v(c4) = exp (-6)` and a change scales c4 by u^-4.
A multiplicative model requires `v(c4') = 1`, impossible because
4 does not divide 6 in the discrete value group. -/
namespace E34Bad2
open WithZero IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum
noncomputable section

set_option maxHeartbeats 1500000

private theorem fourth_power_ne_exp_six (x : ℤᵐ⁰) : x ^ 4 ≠ exp (6:ℤ) := by
  intro h
  have hx : x ≠ 0 := by
    intro h0
    rw [h0,zero_pow (by decide : (4:ℕ)≠0)] at h
    exact (WithZero.exp_ne_zero h.symm)
  have hxlog : exp x.log = x := exp_log hx
  rw [←hxlog, ←exp_nsmul] at h
  have hi := exp_injective h
  simp only [nsmul_eq_mul] at hi
  omega

variable (R:Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K:Type*} [Field K] [Algebra R K] [IsFractionRing R K]

private abbrev v : K → ℤᵐ⁰ := valuation K (maximalIdeal R)

theorem not_multiplicative_any_change (W:WeierstrassCurve K)
    (hc : v R W.c₄ = exp (-6:ℤ)) (C : WeierstrassCurve.VariableChange K) :
    v R (C • W).c₄ ≠ 1 := by
  simp only [v] at hc ⊢
  rw [WeierstrassCurve.variableChange_c₄,map_mul,map_pow,hc]
  intro h
  have h6 : exp (-6:ℤ) * exp (6:ℤ) = (1:ℤᵐ⁰) := by
    rw [←exp_add]
    norm_num
  have hpow : (v R ((C.u⁻¹:Kˣ):K))^4 = exp (6:ℤ) := by
    calc
      _ = ((v R ((C.u⁻¹:Kˣ):K))^4) *
        (exp (-6:ℤ)*exp (6:ℤ)) := by rw [h6,mul_one]
      _ = exp (6:ℤ) := by rw [←mul_assoc,h,one_mul]
  exact fourth_power_ne_exp_six _ hpow

theorem not_multiplicative_minimal (W:WeierstrassCurve K)
    (hc:v R W.c₄=exp (-6:ℤ)) :
    ¬ (W.minimal R).HasMultiplicativeReduction R := by
  intro h
  exact not_multiplicative_any_change R W hc _ h.multiplicativeReduction

#print axioms not_multiplicative_any_change
#print axioms not_multiplicative_minimal
end
end E34Bad2
