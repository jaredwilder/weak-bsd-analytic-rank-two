import PanelCore
namespace E34Cert
open E34Moment FearlessSeriesBracket
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem nodeq07 : (((691/1000):ℚ):ℝ) ≤ q C ((8:ℕ):ℝ) ∧ q C ((8:ℕ):ℝ) ≤ (((34551/50000):ℚ):ℝ) := by
  exact qnode 8 (691/1000) (34551/50000) (by decide +kernel) (by decide +kernel)
theorem nodelog07 : (((207/100):ℚ):ℝ) ≤ Real.log ((8:ℕ):ℝ) ∧ Real.log ((8:ℕ):ℝ) ≤ (((52/25):ℚ):ℝ) := by
  exact lognode 8 3 (207/100) (52/25) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms nodeq07
#print axioms nodelog07
end E34Cert
