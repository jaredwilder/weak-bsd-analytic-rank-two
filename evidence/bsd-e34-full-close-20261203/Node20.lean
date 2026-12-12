import PanelCore
namespace E34Cert
open E34Moment FearlessSeriesBracket
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem nodeq20 : (((31/10000):ℚ):ℝ) ≤ q C ((125:ℕ):ℝ) ∧ q C ((125:ℕ):ℝ) ≤ (((311/100000):ℚ):ℝ) := by
  exact qnode 125 (31/10000) (311/100000) (by decide +kernel) (by decide +kernel)
theorem nodelog20 : (((241/50):ℚ):ℝ) ≤ Real.log ((125:ℕ):ℝ) ∧ Real.log ((125:ℕ):ℝ) ≤ (((483/100):ℚ):ℝ) := by
  exact lognode 125 6 (241/50) (483/100) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms nodeq20
#print axioms nodelog20
end E34Cert
