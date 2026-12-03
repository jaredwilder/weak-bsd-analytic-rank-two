import PanelCore
namespace E34Cert
open E34Moment FearlessSeriesBracket
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem nodeq14 : (((2481/12500):ℚ):ℝ) ≤ q C ((35:ℕ):ℝ) ∧ q C ((35:ℕ):ℝ) ≤ (((19851/100000):ℚ):ℝ) := by
  exact qnode 35 (2481/12500) (19851/100000) (by decide +kernel) (by decide +kernel)
theorem nodelog14 : (((71/20):ℚ):ℝ) ≤ Real.log ((35:ℕ):ℝ) ∧ Real.log ((35:ℕ):ℝ) ≤ (((89/25):ℚ):ℝ) := by
  exact lognode 35 5 (71/20) (89/25) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms nodeq14
#print axioms nodelog14
end E34Cert
