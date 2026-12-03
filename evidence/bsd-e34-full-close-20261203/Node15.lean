import PanelCore
namespace E34Cert
open E34Moment FearlessSeriesBracket
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem nodeq15 : (((7877/50000):ℚ):ℝ) ≤ q C ((40:ℕ):ℝ) ∧ q C ((40:ℕ):ℝ) ≤ (((3939/25000):ℚ):ℝ) := by
  exact qnode 40 (7877/50000) (3939/25000) (by decide +kernel) (by decide +kernel)
theorem nodelog15 : (((92/25):ℚ):ℝ) ≤ Real.log ((40:ℕ):ℝ) ∧ Real.log ((40:ℕ):ℝ) ≤ (((369/100):ℚ):ℝ) := by
  exact lognode 40 5 (92/25) (369/100) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms nodeq15
#print axioms nodelog15
end E34Cert
