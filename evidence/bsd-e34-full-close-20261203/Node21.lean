import PanelCore
namespace E34Cert
open E34Moment FearlessSeriesBracket
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem nodeq21 : (((97/100000):ℚ):ℝ) ≤ q C ((150:ℕ):ℝ) ∧ q C ((150:ℕ):ℝ) ≤ (((49/50000):ℚ):ℝ) := by
  exact qnode 150 (97/100000) (49/50000) (by decide +kernel) (by decide +kernel)
theorem nodelog21 : (((501/100):ℚ):ℝ) ≤ Real.log ((150:ℕ):ℝ) ∧ Real.log ((150:ℕ):ℝ) ≤ (((251/50):ℚ):ℝ) := by
  exact lognode 150 7 (501/100) (251/50) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms nodeq21
#print axioms nodelog21
end E34Cert
