import Node06
import Node07
namespace E34Cert
open E34Moment FearlessSeriesBracket MeasureTheory Set
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem panel06 (hTab : ∀ k < 300, a k = (tab k:ℝ)) :
    (((11/100):ℚ):ℝ) ≤ ∫ t in Ioc ((7:ℕ):ℝ) ((8:ℕ):ℝ), Real.log t^2*f t := by
  exact cell hTab 7 8 (by decide) (by decide) (691/1000) (72369/100000) (3/100) (97/50) (52/25) (11/100)
    (by decide +kernel) (by decide +kernel) nodeq07.1 nodeq06.2
    (by decide +kernel) (by decide +kernel) nodelog06.1 nodelog07.2 (by decide +kernel)
#print axioms panel06
end E34Cert
