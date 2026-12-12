import PanelCore
namespace E34Cert
open E34Moment FearlessSeriesBracket
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem nodeq18 : (((3127/100000):ℚ):ℝ) ≤ q C ((75:ℕ):ℝ) ∧ q C ((75:ℕ):ℝ) ≤ (((391/12500):ℚ):ℝ) := by
  exact qnode 75 (3127/100000) (391/12500) (by decide +kernel) (by decide +kernel)
theorem nodelog18 : (((431/100):ℚ):ℝ) ≤ Real.log ((75:ℕ):ℝ) ∧ Real.log ((75:ℕ):ℝ) ≤ (((108/25):ℚ):ℝ) := by
  exact lognode 75 6 (431/100) (108/25) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms nodeq18
#print axioms nodelog18
end E34Cert
