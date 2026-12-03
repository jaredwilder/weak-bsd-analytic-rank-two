import PanelCore
namespace E34Cert
open E34Moment FearlessSeriesBracket
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem nodeq16 : (((1563/12500):ℚ):ℝ) ≤ q C ((45:ℕ):ℝ) ∧ q C ((45:ℕ):ℝ) ≤ (((12507/100000):ℚ):ℝ) := by
  exact qnode 45 (1563/12500) (12507/100000) (by decide +kernel) (by decide +kernel)
theorem nodelog16 : (((19/5):ℚ):ℝ) ≤ Real.log ((45:ℕ):ℝ) ∧ Real.log ((45:ℕ):ℝ) ≤ (((381/100):ℚ):ℝ) := by
  exact lognode 45 5 (19/5) (381/100) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms nodeq16
#print axioms nodelog16
end E34Cert
