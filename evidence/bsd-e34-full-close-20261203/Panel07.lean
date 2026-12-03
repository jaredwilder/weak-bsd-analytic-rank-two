import Node07
import Node08
namespace E34Cert
open E34Moment FearlessSeriesBracket MeasureTheory Set
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem panel07 (hTab : ∀ k < 300, a k = (tab k:ℝ)) :
    (((77/100):ℚ):ℝ) ≤ ∫ t in Ioc ((8:ℕ):ℝ) ((9:ℕ):ℝ), Real.log t^2*f t := by
  exact cell hTab 8 9 (by decide) (by decide) (3299/5000) (34551/50000) (9/50) (207/100) (11/5) (77/100)
    (by decide +kernel) (by decide +kernel) nodeq08.1 nodeq07.2
    (by decide +kernel) (by decide +kernel) nodelog07.1 nodelog08.2 (by decide +kernel)
#print axioms panel07
end E34Cert
