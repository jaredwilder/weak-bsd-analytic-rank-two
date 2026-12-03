import PanelCore
namespace E34Cert
open E34Moment FearlessSeriesBracket
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem nodeq11 : (((9923/25000):ℚ):ℝ) ≤ q C ((20:ℕ):ℝ) ∧ q C ((20:ℕ):ℝ) ≤ (((19847/50000):ℚ):ℝ) := by
  exact qnode 20 (9923/25000) (19847/50000) (by decide +kernel) (by decide +kernel)
theorem nodelog11 : (((299/100):ℚ):ℝ) ≤ Real.log ((20:ℕ):ℝ) ∧ Real.log ((20:ℕ):ℝ) ≤ (((3):ℚ):ℝ) := by
  exact lognode 20 4 (299/100) (3) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms nodeq11
#print axioms nodelog11
end E34Cert
