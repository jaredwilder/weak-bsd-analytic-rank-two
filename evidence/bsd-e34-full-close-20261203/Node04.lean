import PanelCore
namespace E34Cert
open E34Moment FearlessSeriesBracket
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem nodeq04 : (((79373/100000):ℚ):ℝ) ≤ q C ((5:ℕ):ℝ) ∧ q C ((5:ℕ):ℝ) ≤ (((127/160):ℚ):ℝ) := by
  exact qnode 5 (79373/100000) (127/160) (by decide +kernel) (by decide +kernel)
theorem nodelog04 : (((8/5):ℚ):ℝ) ≤ Real.log ((5:ℕ):ℝ) ∧ Real.log ((5:ℕ):ℝ) ≤ (((161/100):ℚ):ℝ) := by
  exact lognode 5 2 (8/5) (161/100) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms nodeq04
#print axioms nodelog04
end E34Cert
