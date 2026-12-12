import Node05
import Node06
namespace E34Cert
open E34Moment FearlessSeriesBracket MeasureTheory Set
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem panel05 (hTab : ∀ k < 300, a k = (tab k:ℝ)) :
    (((-77/100):ℚ):ℝ) ≤ ∫ t in Ioc ((6:ℕ):ℝ) ((7:ℕ):ℝ), Real.log t^2*f t := by
  exact cell hTab 6 7 (by decide) (by decide) (72367/100000) (75791/100000) (-1/5) (179/100) (39/20) (-77/100)
    (by decide +kernel) (by decide +kernel) nodeq06.1 nodeq05.2
    (by decide +kernel) (by decide +kernel) nodelog05.1 nodelog06.2 (by decide +kernel)
#print axioms panel05
end E34Cert
