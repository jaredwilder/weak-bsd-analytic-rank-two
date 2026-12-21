import PanelCore
namespace E34Cert
open E34Moment FearlessSeriesBracket
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem nodeq12 : (((1969/6250):ℚ):ℝ) ≤ q C ((25:ℕ):ℝ) ∧ q C ((25:ℕ):ℝ) ≤ (((31507/100000):ℚ):ℝ) := by
  exact qnode 25 (1969/6250) (31507/100000) (by decide +kernel) (by decide +kernel)
theorem nodelog12 : (((321/100):ℚ):ℝ) ≤ Real.log ((25:ℕ):ℝ) ∧ Real.log ((25:ℕ):ℝ) ≤ (((161/50):ℚ):ℝ) := by
  exact lognode 25 4 (321/100) (161/50) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms nodeq12
#print axioms nodelog12
end E34Cert
