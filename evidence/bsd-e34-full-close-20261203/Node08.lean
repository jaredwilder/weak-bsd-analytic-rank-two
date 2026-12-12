import PanelCore
namespace E34Cert
open E34Moment FearlessSeriesBracket
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem nodeq08 : (((3299/5000):ℚ):ℝ) ≤ q C ((9:ℕ):ℝ) ∧ q C ((9:ℕ):ℝ) ≤ (((32991/50000):ℚ):ℝ) := by
  exact qnode 9 (3299/5000) (32991/50000) (by decide +kernel) (by decide +kernel)
theorem nodelog08 : (((219/100):ℚ):ℝ) ≤ Real.log ((9:ℕ):ℝ) ∧ Real.log ((9:ℕ):ℝ) ≤ (((11/5):ℚ):ℝ) := by
  exact lognode 9 3 (219/100) (11/5) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms nodeq08
#print axioms nodelog08
end E34Cert
