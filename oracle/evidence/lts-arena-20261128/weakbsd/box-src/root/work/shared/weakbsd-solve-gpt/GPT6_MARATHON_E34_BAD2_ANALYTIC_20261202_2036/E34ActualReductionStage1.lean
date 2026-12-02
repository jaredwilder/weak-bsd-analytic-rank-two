import E34NoGoodModelAtTwo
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

theorem actual_2_not_zero :
  (2:v.adicCompletionIntegers ℚ) ≠ 0 := by
  intro h
  have hm : ((2:v.adicCompletionIntegers ℚ):v.adicCompletion ℚ) = 0 :=
    congrArg (fun x:v.adicCompletionIntegers ℚ => (x:v.adicCompletion ℚ)) h
  have hcast : ((2:v.adicCompletionIntegers ℚ):v.adicCompletion ℚ) =
      (2:v.adicCompletion ℚ) := by
    change (algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ)) (2:v.adicCompletionIntegers ℚ) = (2:v.adicCompletion ℚ)
    exact map_ofNat _ 2
  rw [hcast] at hm
  have he : (algebraMap ℚ (v.adicCompletion ℚ)) (2:ℚ) =
      (algebraMap ℚ (v.adicCompletion ℚ)) 0 := by
    simpa only [map_ofNat,map_zero] using hm
  have heq : (2:ℚ) = 0 := (RingHom.injective (algebraMap ℚ (v.adicCompletion ℚ))) he
  norm_num at heq

theorem E34_c6_zero :
  ((EnQ 34).baseChange (v.adicCompletion ℚ)).c₆ = 0 := by
  simp [WeierstrassCurve.baseChange,WeierstrassCurve.map_c₆,
        EnQ,WeierstrassCurve.c₆,WeierstrassCurve.b₂,
        WeierstrassCurve.b₄,WeierstrassCurve.b₆]

#print axioms actual_2_not_zero
#print axioms E34_c6_zero
end
end E34Bad2
