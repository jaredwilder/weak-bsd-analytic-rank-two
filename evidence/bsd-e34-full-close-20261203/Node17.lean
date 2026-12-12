import PanelCore
namespace E34Cert
open E34Moment FearlessSeriesBracket
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem nodeq17 : (((397/4000):ℚ):ℝ) ≤ q C ((50:ℕ):ℝ) ∧ q C ((50:ℕ):ℝ) ≤ (((9927/100000):ℚ):ℝ) := by
  exact qnode 50 (397/4000) (9927/100000) (by decide +kernel) (by decide +kernel)
theorem nodelog17 : (((391/100):ℚ):ℝ) ≤ Real.log ((50:ℕ):ℝ) ∧ Real.log ((50:ℕ):ℝ) ≤ (((98/25):ℚ):ℝ) := by
  exact lognode 50 5 (391/100) (98/25) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms nodeq17
#print axioms nodelog17
end E34Cert
