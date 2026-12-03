import Node02
import Node03
namespace E34Cert
open E34Moment FearlessSeriesBracket MeasureTheory Set
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem panel02 (hTab : ∀ k < 300, a k = (tab k:ℝ)) :
    (((-89/20):ℚ):ℝ) ≤ ∫ t in Ioc ((3:ℕ):ℝ) ((4:ℕ):ℝ), Real.log t^2*f t := by
  exact cell hTab 3 4 (by decide) (by decide) (41563/50000) (43529/50000) (-23/10) (109/100) (139/100) (-89/20)
    (by decide +kernel) (by decide +kernel) nodeq03.1 nodeq02.2
    (by decide +kernel) (by decide +kernel) nodelog02.1 nodelog03.2 (by decide +kernel)
#print axioms panel02
end E34Cert
