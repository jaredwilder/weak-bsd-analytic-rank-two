import E34ActualTwoAdditiveGeneric
import E34ActualBad17
import FearlessSquarefreeCoeff
import Mathlib
/-!
This theorem is on Mathlib's native completion of Q at actual
2-adic HeightOneSpectrum place, and the ORIGINAL E34 curve used
by the E34 Hasse-Weil L-function. The generic DVR theorem is
instantiated using real valuation of 2 and exact odd units 3,17.
-/
namespace E34Local2
open WithZero IsDiscreteValuationRing WeierstrassCurve IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField IsLocalRing
set_option maxHeartbeats 1500000
noncomputable section

variable (v:HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
  (hv:v.asIdeal = Ideal.span {((2:ℤ):NumberField.RingOfIntegers ℚ)})

private theorem hunit (hv:v.asIdeal = Ideal.span {((2:ℤ):NumberField.RingOfIntegers ℚ)}) (n:ℤ) (hn: ¬ (2:ℤ) ∣ n) :
  HeightOneSpectrum.valuation (v.adicCompletion ℚ)
   (maximalIdeal (v.adicCompletionIntegers ℚ))
   (n:v.adicCompletion ℚ) = 1 := by
  apply dvr_val_unit v
  rw [hv,Ideal.mem_span_singleton]
  rintro ⟨c,hc⟩
  have he := congrArg Rat.ringOfIntegersEquiv hc
  simp only [map_mul,map_intCast] at he
  exact hn ⟨_,by exact_mod_cast he⟩

private theorem actualE34_model_eq :
 ((FearlessSquarefreeCoeff.EnQ 34).baseChange (v.adicCompletion ℚ)) =
   (E34K (K:=v.adicCompletion ℚ)) := by
  ext <;> norm_num [FearlessSquarefreeCoeff.EnQ,E34K,WeierstrassCurve.baseChange]

theorem actual_E34_at_rational_prime_two_is_additive
 (hv:v.asIdeal = Ideal.span {((2:ℤ):NumberField.RingOfIntegers ℚ)}) :
  (((FearlessSquarefreeCoeff.EnQ 34).baseChange (v.adicCompletion ℚ)).minimal
       (v.adicCompletionIntegers ℚ)).HasAdditiveReduction
       (v.adicCompletionIntegers ℚ) := by
  rw [actualE34_model_eq v]
  apply actual_E34_minimal_has_additive_reduction
      (v.adicCompletionIntegers ℚ)
  · exact dvr_val_two v hv
  · exact hunit v hv 3 (by norm_num)
  · exact hunit v hv 17 (by norm_num)

#print axioms actual_E34_at_rational_prime_two_is_additive
end
end E34Local2
