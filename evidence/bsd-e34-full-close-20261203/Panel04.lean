import Node04
import Node05
namespace E34Cert
open E34Moment FearlessSeriesBracket MeasureTheory Set
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem panel04 (hTab : ∀ k < 300, a k = (tab k:ℝ)) :
    (((-37/20):ℚ):ℝ) ≤ ∫ t in Ioc ((5:ℕ):ℝ) ((6:ℕ):ℝ), Real.log t^2*f t := by
  exact cell hTab 5 6 (by decide) (by decide) (75789/100000) (127/160) (-57/100) (8/5) (9/5) (-37/20)
    (by decide +kernel) (by decide +kernel) nodeq05.1 nodeq04.2
    (by decide +kernel) (by decide +kernel) nodelog04.1 nodelog05.2 (by decide +kernel)
#print axioms panel04
end E34Cert
