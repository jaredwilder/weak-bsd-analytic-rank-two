import Node10
import Node11
namespace E34Cert
open E34Moment FearlessSeriesBracket MeasureTheory Set
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem panel10 (hTab : ∀ k < 300, a k = (tab k:ℝ)) :
    (((583/50):ℚ):ℝ) ≤ ∫ t in Ioc ((15:ℕ):ℝ) ((20:ℕ):ℝ), Real.log t^2*f t := by
  exact cell hTab 15 20 (by decide) (by decide) (9923/25000) (50009/100000) (8/25) (27/10) (3) (583/50)
    (by decide +kernel) (by decide +kernel) nodeq11.1 nodeq10.2
    (by decide +kernel) (by decide +kernel) nodelog10.1 nodelog11.2 (by decide +kernel)
#print axioms panel10
end E34Cert
