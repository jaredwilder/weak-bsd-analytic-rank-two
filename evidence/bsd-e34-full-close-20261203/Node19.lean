import PanelCore
namespace E34Cert
open E34Moment FearlessSeriesBracket
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem nodeq19 : (((197/20000):ℚ):ℝ) ≤ q C ((100:ℕ):ℝ) ∧ q C ((100:ℕ):ℝ) ≤ (((493/50000):ℚ):ℝ) := by
  exact qnode 100 (197/20000) (493/50000) (by decide +kernel) (by decide +kernel)
theorem nodelog19 : (((23/5):ℚ):ℝ) ≤ Real.log ((100:ℕ):ℝ) ∧ Real.log ((100:ℕ):ℝ) ≤ (((461/100):ℚ):ℝ) := by
  exact lognode 100 6 (23/5) (461/100) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms nodeq19
#print axioms nodelog19
end E34Cert
