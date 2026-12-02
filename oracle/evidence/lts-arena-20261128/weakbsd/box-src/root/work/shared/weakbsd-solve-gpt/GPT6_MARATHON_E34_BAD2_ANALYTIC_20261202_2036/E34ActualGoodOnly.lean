import E34ActualReductionStage1
import E34NoGoodModelIntCast
import Mathlib
/-! True local E34 bad2 GOOD-reduction obstruction, actual native curve. -/
namespace E34Bad2
open IsDedekindDomain NumberField WeierstrassCurve IsDiscreteValuationRing
open FearlessSquarefreeCoeff
noncomputable section
set_option maxHeartbeats 1500000

variable (v:HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
  (hv:v.asIdeal = Ideal.span {((2:ℤ):NumberField.RingOfIntegers ℚ)})

include hv

theorem actual_E34_not_good_at_two :
  ¬ (((EnQ 34).baseChange (v.adicCompletion ℚ)).minimal
     (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ) := by
  let R := v.adicCompletionIntegers ℚ
  let K := v.adicCompletion ℚ
  let W : WeierstrassCurve K := (EnQ 34).baseChange K
  have hgen : IsLocalRing.maximalIdeal R = Ideal.span {((2:ℤ):R)} :=
    completion_maximalIdeal_eq v (by norm_num : (2:ℤ)≠0) hv
  have h2 : (2:R) ≠0 := actual_2_not_zero v
  have hc6 : W.c₆ = 0 := E34_c6_zero v
  have hc4 : (IsDedekindDomain.HeightOneSpectrum.valuation K (maximalIdeal R)) W.c₄ =
      WithZero.exp (-6:ℤ) := (E34ComplexPeriod.E34_vals_at_two v hv).2
  change ¬ (W.minimal R).HasGoodReduction R
  exact E34Bad2.not_good_minimal_integer_two R W hgen h2 hc4 hc6

#print axioms actual_E34_not_good_at_two
end
end E34Bad2
