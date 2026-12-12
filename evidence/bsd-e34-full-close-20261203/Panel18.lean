import Node18
import Node19
namespace E34Cert
open E34Moment FearlessSeriesBracket MeasureTheory Set
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem panel18 (hTab : ∀ k < 300, a k = (tab k:ℝ)) :
    (((0):ℚ):ℝ) ≤ ∫ t in Ioc ((75:ℕ):ℝ) ((100:ℕ):ℝ), Real.log t^2*f t := by
  exact cell hTab 75 100 (by decide) (by decide) (197/20000) (391/12500) (0) (431/100) (461/100) (0)
    (by decide +kernel) (by decide +kernel) nodeq19.1 nodeq18.2
    (by decide +kernel) (by decide +kernel) nodelog18.1 nodelog19.2 (by decide +kernel)
#print axioms panel18
end E34Cert
