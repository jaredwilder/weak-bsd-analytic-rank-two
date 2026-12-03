import Node08
import Node09
namespace E34Cert
open E34Moment FearlessSeriesBracket MeasureTheory Set
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem panel08 (hTab : ∀ k < 300, a k = (tab k:ℝ)) :
    (((67/50):ℚ):ℝ) ≤ ∫ t in Ioc ((9:ℕ):ℝ) ((10:ℕ):ℝ), Real.log t^2*f t := by
  exact cell hTab 9 10 (by decide) (by decide) (63001/100000) (32991/50000) (7/25) (219/100) (231/100) (67/50)
    (by decide +kernel) (by decide +kernel) nodeq09.1 nodeq08.2
    (by decide +kernel) (by decide +kernel) nodelog08.1 nodelog09.2 (by decide +kernel)
#print axioms panel08
end E34Cert
