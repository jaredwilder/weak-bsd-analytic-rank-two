import Node20
import Node21
namespace E34Cert
open E34Moment FearlessSeriesBracket MeasureTheory Set
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem panel20 (hTab : ∀ k < 300, a k = (tab k:ℝ)) :
    (((0):ℚ):ℝ) ≤ ∫ t in Ioc ((125:ℕ):ℝ) ((150:ℕ):ℝ), Real.log t^2*f t := by
  exact cell hTab 125 150 (by decide) (by decide) (97/100000) (311/100000) (0) (241/50) (251/50) (0)
    (by decide +kernel) (by decide +kernel) nodeq21.1 nodeq20.2
    (by decide +kernel) (by decide +kernel) nodelog20.1 nodelog21.2 (by decide +kernel)
#print axioms panel20
end E34Cert
