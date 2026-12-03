import PanelCore
namespace E34Cert
open E34Moment FearlessSeriesBracket
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem nodeq03 : (((41563/50000):ℚ):ℝ) ≤ q C ((4:ℕ):ℝ) ∧ q C ((4:ℕ):ℝ) ≤ (((10391/12500):ℚ):ℝ) := by
  exact qnode 4 (41563/50000) (10391/12500) (by decide +kernel) (by decide +kernel)
theorem nodelog03 : (((69/50):ℚ):ℝ) ≤ Real.log ((4:ℕ):ℝ) ∧ Real.log ((4:ℕ):ℝ) ≤ (((139/100):ℚ):ℝ) := by
  exact lognode 4 2 (69/50) (139/100) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms nodeq03
#print axioms nodelog03
end E34Cert
