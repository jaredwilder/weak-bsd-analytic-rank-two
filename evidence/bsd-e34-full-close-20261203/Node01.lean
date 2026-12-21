import PanelCore
namespace E34Cert
open E34Moment FearlessSeriesBracket
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem nodeq01 : (((91173/100000):ℚ):ℝ) ≤ q C ((2:ℕ):ℝ) ∧ q C ((2:ℕ):ℝ) ≤ (((3647/4000):ℚ):ℝ) := by
  exact qnode 2 (91173/100000) (3647/4000) (by decide +kernel) (by decide +kernel)
theorem nodelog01 : (((69/100):ℚ):ℝ) ≤ Real.log ((2:ℕ):ℝ) ∧ Real.log ((2:ℕ):ℝ) ≤ (((7/10):ℚ):ℝ) := by
  exact lognode 2 1 (69/100) (7/10) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms nodeq01
#print axioms nodelog01
end E34Cert
