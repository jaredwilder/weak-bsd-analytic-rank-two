import Node11
import Node12
namespace E34Cert
open E34Moment FearlessSeriesBracket MeasureTheory Set
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem panel11 (hTab : ∀ k < 300, a k = (tab k:ℝ)) :
    (((324/25):ℚ):ℝ) ≤ ∫ t in Ioc ((20:ℕ):ℝ) ((25:ℕ):ℝ), Real.log t^2*f t := by
  exact cell hTab 20 25 (by decide) (by decide) (1969/6250) (19847/50000) (29/100) (299/100) (161/50) (324/25)
    (by decide +kernel) (by decide +kernel) nodeq12.1 nodeq11.2
    (by decide +kernel) (by decide +kernel) nodelog11.1 nodelog12.2 (by decide +kernel)
#print axioms panel11
end E34Cert
