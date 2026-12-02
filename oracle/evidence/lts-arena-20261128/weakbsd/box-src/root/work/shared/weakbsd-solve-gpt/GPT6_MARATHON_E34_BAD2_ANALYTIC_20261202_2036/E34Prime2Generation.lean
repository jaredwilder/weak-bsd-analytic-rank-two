import E34ActualReductionStage1
import Mathlib
namespace E34Bad2
open IsDedekindDomain NumberField WeierstrassCurve IsDiscreteValuationRing
noncomputable section
set_option maxHeartbeats 1500000
variable (v:HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
  (hv:v.asIdeal = Ideal.span {((2:ℤ):NumberField.RingOfIntegers ℚ)})
include hv

theorem actual_two_generates_max_ideal :
  IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) =
  Ideal.span {((2:ℤ):v.adicCompletionIntegers ℚ)} := by
  exact completion_maximalIdeal_eq v (by norm_num : (2:ℤ)≠0) hv

#print axioms actual_two_generates_max_ideal
end
end E34Bad2
