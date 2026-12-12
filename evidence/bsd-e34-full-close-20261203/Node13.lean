import PanelCore
namespace E34Cert
open E34Moment FearlessSeriesBracket
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem nodeq13 : (((12503/50000):ℚ):ℝ) ≤ q C ((30:ℕ):ℝ) ∧ q C ((30:ℕ):ℝ) ≤ (((25009/100000):ℚ):ℝ) := by
  exact qnode 30 (12503/50000) (25009/100000) (by decide +kernel) (by decide +kernel)
theorem nodelog13 : (((17/5):ℚ):ℝ) ≤ Real.log ((30:ℕ):ℝ) ∧ Real.log ((30:ℕ):ℝ) ≤ (((341/100):ℚ):ℝ) := by
  exact lognode 30 4 (17/5) (341/100) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms nodeq13
#print axioms nodelog13
end E34Cert
