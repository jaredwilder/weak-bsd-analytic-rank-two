import Node00
import Node01
namespace E34Cert
open E34Moment FearlessSeriesBracket MeasureTheory Set
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem panel00 (hTab : ∀ k < 300, a k = (tab k:ℝ)) :
    (((-191/25):ℚ):ℝ) ≤ ∫ t in Ioc ((1:ℕ):ℝ) ((2:ℕ):ℝ), Real.log t^2*f t := by
  exact cell hTab 1 2 (by decide) (by decide) (91173/100000) (47743/50000) (-1559/100) (0) (7/10) (-191/25)
    (by decide +kernel) (by decide +kernel) nodeq01.1 nodeq00.2
    (by decide +kernel) (by decide +kernel) nodelog00.1 nodelog01.2 (by decide +kernel)
#print axioms panel00
end E34Cert
