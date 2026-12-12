import Node09
import Node10
namespace E34Cert
open E34Moment FearlessSeriesBracket MeasureTheory Set
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem panel09 (hTab : ∀ k < 300, a k = (tab k:ℝ)) :
    (((152/25):ℚ):ℝ) ≤ ∫ t in Ioc ((10:ℕ):ℝ) ((15:ℕ):ℝ), Real.log t^2*f t := by
  exact cell hTab 10 15 (by decide) (by decide) (25003/50000) (63003/100000) (23/100) (23/10) (271/100) (152/25)
    (by decide +kernel) (by decide +kernel) nodeq10.1 nodeq09.2
    (by decide +kernel) (by decide +kernel) nodelog09.1 nodelog10.2 (by decide +kernel)
#print axioms panel09
end E34Cert
