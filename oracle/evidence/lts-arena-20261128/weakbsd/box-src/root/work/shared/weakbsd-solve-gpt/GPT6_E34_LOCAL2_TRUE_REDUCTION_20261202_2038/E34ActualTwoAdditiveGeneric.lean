import E34NoGoodActualTwo
import Mathlib
/-!
Native E34 y²=x³−1156x is additive in EVERY 2-adic DVR
with valuation v(2)=exp(-1), units v(3)=v(17)=1.
No model choice, no fake reduction factor, all source-proven.
-/
namespace E34Local2
open WithZero IsDiscreteValuationRing WeierstrassCurve IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField IsLocalRing
set_option maxHeartbeats 1500000
noncomputable section

variable (R:Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K:Type*} [Field K] [Algebra R K] [IsFractionRing R K]

private theorem actualE34_c4_val
  (h2:valuation K (maximalIdeal R) (2:K)=exp (-1:ℤ))
  (h3:valuation K (maximalIdeal R) (3:K)=1)
  (h17:valuation K (maximalIdeal R) (17:K)=1) :
  valuation K (maximalIdeal R) (E34K (K:=K)).c₄ = exp (-6:ℤ) := by
  have he:(E34K (K:=K)).c₄=(2:K)^6*3*(17:K)^2 := by
    simp [E34K,WeierstrassCurve.c₄,WeierstrassCurve.b₂,
      WeierstrassCurve.b₄]
    ring
  rw [he,map_mul,map_mul,map_pow,map_pow,h2,h3,h17,one_pow,mul_one,mul_one,←WithZero.exp_nsmul]
  norm_num

/-- Actual native minimal E34: NO multiplicative reduction.
The invariant's 2-adic exponent is 6, not divisible by 4, so
no variable change can possibly make c4 a unit. -/
theorem actual_E34_minimal_cannot_have_multiplicative_reduction
  (h2:valuation K (maximalIdeal R) (2:K)=exp (-1:ℤ))
  (h3:valuation K (maximalIdeal R) (3:K)=1)
  (h17:valuation K (maximalIdeal R) (17:K)=1):
  ¬ ((E34K (K:=K)).minimal R).HasMultiplicativeReduction R :=
  never_multiplicative_of_c4_val_six R _ (actualE34_c4_val R h2 h3 h17)

/-- The actual E34 minimal Q2 model is ADDITIVE, in Mathlib's
original reduction predicate. This is an honest arithmetic statement,
not just the absence of other branches. -/
theorem actual_E34_minimal_has_additive_reduction
  (h2:valuation K (maximalIdeal R) (2:K)=exp (-1:ℤ))
  (h3:valuation K (maximalIdeal R) (3:K)=1)
  (h17:valuation K (maximalIdeal R) (17:K)=1):
  ((E34K (K:=K)).minimal R).HasAdditiveReduction R := by
  have h := WeierstrassCurve.hasGoodReduction_or_hasMultiplicativeReduction_or_hasAdditiveReduction R
    (W := (E34K (K:=K)).minimal R)
  rcases h with hg | hm | ha
  · exact False.elim (actual_E34_minimal_cannot_have_good_reduction R h2 h3 h17 hg)
  · exact False.elim (actual_E34_minimal_cannot_have_multiplicative_reduction R h2 h3 h17 hm)
  · exact ha

#print axioms actual_E34_minimal_cannot_have_multiplicative_reduction
#print axioms actual_E34_minimal_has_additive_reduction
end
end E34Local2
