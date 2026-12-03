import PanelCore
namespace E34Cert
open E34Moment FearlessSeriesBracket
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem nodeq02 : (((87057/100000):ℚ):ℝ) ≤ q C ((3:ℕ):ℝ) ∧ q C ((3:ℕ):ℝ) ≤ (((43529/50000):ℚ):ℝ) := by
  exact qnode 3 (87057/100000) (43529/50000) (by decide +kernel) (by decide +kernel)
theorem nodelog02 : (((109/100):ℚ):ℝ) ≤ Real.log ((3:ℕ):ℝ) ∧ Real.log ((3:ℕ):ℝ) ≤ (((11/10):ℚ):ℝ) := by
  exact lognode 3 1 (109/100) (11/10) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms nodeq02
#print axioms nodelog02
end E34Cert
