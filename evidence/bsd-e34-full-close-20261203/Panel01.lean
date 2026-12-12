import Node01
import Node02
namespace E34Cert
open E34Moment FearlessSeriesBracket MeasureTheory Set
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem panel01 (hTab : ∀ k < 300, a k = (tab k:ℝ)) :
    (((-29/5):ℚ):ℝ) ≤ ∫ t in Ioc ((2:ℕ):ℝ) ((3:ℕ):ℝ), Real.log t^2*f t := by
  exact cell hTab 2 3 (by decide) (by decide) (87057/100000) (3647/4000) (-479/100) (69/100) (11/10) (-29/5)
    (by decide +kernel) (by decide +kernel) nodeq02.1 nodeq01.2
    (by decide +kernel) (by decide +kernel) nodelog01.1 nodelog02.2 (by decide +kernel)
#print axioms panel01
end E34Cert
