import PanelCore
namespace E34Cert
open E34Moment FearlessSeriesBracket
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem nodeq00 : (((19097/20000):ℚ):ℝ) ≤ q C ((1:ℕ):ℝ) ∧ q C ((1:ℕ):ℝ) ≤ (((47743/50000):ℚ):ℝ) := by
  exact qnode 1 (19097/20000) (47743/50000) (by decide +kernel) (by decide +kernel)
theorem nodelog00 : (((0):ℚ):ℝ) ≤ Real.log ((1:ℕ):ℝ) ∧ Real.log ((1:ℕ):ℝ) ≤ (((0):ℚ):ℝ) := by
  exact lognode 1 0 (0) (0) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms nodeq00
#print axioms nodelog00
end E34Cert
