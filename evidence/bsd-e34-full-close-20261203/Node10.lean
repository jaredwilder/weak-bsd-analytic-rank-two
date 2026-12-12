import PanelCore
namespace E34Cert
open E34Moment FearlessSeriesBracket
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem nodeq10 : (((25003/50000):ℚ):ℝ) ≤ q C ((15:ℕ):ℝ) ∧ q C ((15:ℕ):ℝ) ≤ (((50009/100000):ℚ):ℝ) := by
  exact qnode 15 (25003/50000) (50009/100000) (by decide +kernel) (by decide +kernel)
theorem nodelog10 : (((27/10):ℚ):ℝ) ≤ Real.log ((15:ℕ):ℝ) ∧ Real.log ((15:ℕ):ℝ) ≤ (((271/100):ℚ):ℝ) := by
  exact lognode 15 3 (27/10) (271/100) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms nodeq10
#print axioms nodelog10
end E34Cert
