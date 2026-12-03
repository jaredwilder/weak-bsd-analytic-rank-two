import Node16
import Node17
namespace E34Cert
open E34Moment FearlessSeriesBracket MeasureTheory Set
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem panel16 (hTab : ∀ k < 300, a k = (tab k:ℝ)) :
    (((649/100):ℚ):ℝ) ≤ ∫ t in Ioc ((45:ℕ):ℝ) ((50:ℕ):ℝ), Real.log t^2*f t := by
  exact cell hTab 45 50 (by decide) (by decide) (397/4000) (12507/100000) (9/100) (19/5) (98/25) (649/100)
    (by decide +kernel) (by decide +kernel) nodeq17.1 nodeq16.2
    (by decide +kernel) (by decide +kernel) nodelog16.1 nodelog17.2 (by decide +kernel)
#print axioms panel16
end E34Cert
