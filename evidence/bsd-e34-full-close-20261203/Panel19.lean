import Node19
import Node20
namespace E34Cert
open E34Moment FearlessSeriesBracket MeasureTheory Set
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem panel19 (hTab : ∀ k < 300, a k = (tab k:ℝ)) :
    (((0):ℚ):ℝ) ≤ ∫ t in Ioc ((100:ℕ):ℝ) ((125:ℕ):ℝ), Real.log t^2*f t := by
  exact cell hTab 100 125 (by decide) (by decide) (31/10000) (493/50000) (0) (23/5) (483/100) (0)
    (by decide +kernel) (by decide +kernel) nodeq20.1 nodeq19.2
    (by decide +kernel) (by decide +kernel) nodelog19.1 nodelog20.2 (by decide +kernel)
#print axioms panel19
end E34Cert
