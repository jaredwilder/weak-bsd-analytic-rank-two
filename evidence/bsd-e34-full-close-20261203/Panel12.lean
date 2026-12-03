import Node12
import Node13
namespace E34Cert
open E34Moment FearlessSeriesBracket MeasureTheory Set
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem panel12 (hTab : ∀ k < 300, a k = (tab k:ℝ)) :
    (((309/25):ℚ):ℝ) ≤ ∫ t in Ioc ((25:ℕ):ℝ) ((30:ℕ):ℝ), Real.log t^2*f t := by
  exact cell hTab 25 30 (by decide) (by decide) (12503/50000) (31507/100000) (6/25) (321/100) (341/100) (309/25)
    (by decide +kernel) (by decide +kernel) nodeq13.1 nodeq12.2
    (by decide +kernel) (by decide +kernel) nodelog12.1 nodelog13.2 (by decide +kernel)
#print axioms panel12
end E34Cert
