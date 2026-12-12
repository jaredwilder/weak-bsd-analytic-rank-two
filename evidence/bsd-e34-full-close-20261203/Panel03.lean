import Node03
import Node04
namespace E34Cert
open E34Moment FearlessSeriesBracket MeasureTheory Set
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem panel03 (hTab : ∀ k < 300, a k = (tab k:ℝ)) :
    (((-153/50):ℚ):ℝ) ≤ ∫ t in Ioc ((4:ℕ):ℝ) ((5:ℕ):ℝ), Real.log t^2*f t := by
  exact cell hTab 4 5 (by decide) (by decide) (79373/100000) (10391/12500) (-59/50) (69/50) (161/100) (-153/50)
    (by decide +kernel) (by decide +kernel) nodeq04.1 nodeq03.2
    (by decide +kernel) (by decide +kernel) nodelog03.1 nodelog04.2 (by decide +kernel)
#print axioms panel03
end E34Cert
