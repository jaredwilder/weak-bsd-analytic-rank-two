import PanelCore
namespace E34Cert
open E34Moment FearlessSeriesBracket
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem nodeq05 : (((75789/100000):ℚ):ℝ) ≤ q C ((6:ℕ):ℝ) ∧ q C ((6:ℕ):ℝ) ≤ (((75791/100000):ℚ):ℝ) := by
  exact qnode 6 (75789/100000) (75791/100000) (by decide +kernel) (by decide +kernel)
theorem nodelog05 : (((179/100):ℚ):ℝ) ≤ Real.log ((6:ℕ):ℝ) ∧ Real.log ((6:ℕ):ℝ) ≤ (((9/5):ℚ):ℝ) := by
  exact lognode 6 2 (179/100) (9/5) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms nodeq05
#print axioms nodelog05
end E34Cert
