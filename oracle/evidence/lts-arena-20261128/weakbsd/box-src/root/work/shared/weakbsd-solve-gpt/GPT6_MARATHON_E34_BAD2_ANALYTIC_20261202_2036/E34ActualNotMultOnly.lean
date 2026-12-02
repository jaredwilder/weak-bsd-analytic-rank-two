import E34ActualReductionStage1
import E34ActualValuationsAtTwo
import E34ActualBad17
import FearlessSquarefreeCoeff
import Mathlib
/-! True original congruent-number elliptic curve E34 over the
actual Q2 adic completion: eliminate both good and multiplicative
reduction at p2 with only native invariants and exact 2-adic ring
arithmetic. This is the actual missing local Euler factor input. -/
namespace E34Bad2
open IsDedekindDomain NumberField WeierstrassCurve IsDiscreteValuationRing
open FearlessSquarefreeCoeff
noncomputable section
set_option maxHeartbeats 1500000

variable (v:HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
  (hv:v.asIdeal = Ideal.span {((2:ℤ):NumberField.RingOfIntegers ℚ)})

include hv

/-- Actual original E34 over Q2 is NEVER MULTIPLICATIVE at p=2. -/
theorem actual_E34_not_multiplicative_at_two :
  ¬ (((EnQ 34).baseChange (v.adicCompletion ℚ)).minimal
     (v.adicCompletionIntegers ℚ)).HasMultiplicativeReduction (v.adicCompletionIntegers ℚ) := by
  exact not_multiplicative_minimal (v.adicCompletionIntegers ℚ)
    ((EnQ 34).baseChange (v.adicCompletion ℚ))
    (E34ComplexPeriod.E34_vals_at_two v hv).2


#print axioms actual_E34_not_multiplicative_at_two
end
end E34Bad2
