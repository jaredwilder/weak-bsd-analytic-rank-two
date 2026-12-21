import Node15
import Node16
namespace E34Cert
open E34Moment FearlessSeriesBracket MeasureTheory Set
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem panel15 (hTab : ∀ k < 300, a k = (tab k:ℝ)) :
    (((203/25):ℚ):ℝ) ≤ ∫ t in Ioc ((40:ℕ):ℝ) ((45:ℕ):ℝ), Real.log t^2*f t := by
  exact cell hTab 40 45 (by decide) (by decide) (1563/12500) (3939/25000) (3/25) (92/25) (381/100) (203/25)
    (by decide +kernel) (by decide +kernel) nodeq16.1 nodeq15.2
    (by decide +kernel) (by decide +kernel) nodelog15.1 nodelog16.2 (by decide +kernel)
#print axioms panel15
end E34Cert
