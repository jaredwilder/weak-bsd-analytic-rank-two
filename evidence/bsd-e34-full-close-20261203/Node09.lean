import PanelCore
namespace E34Cert
open E34Moment FearlessSeriesBracket
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem nodeq09 : (((63001/100000):ℚ):ℝ) ≤ q C ((10:ℕ):ℝ) ∧ q C ((10:ℕ):ℝ) ≤ (((63003/100000):ℚ):ℝ) := by
  exact qnode 10 (63001/100000) (63003/100000) (by decide +kernel) (by decide +kernel)
theorem nodelog09 : (((23/10):ℚ):ℝ) ≤ Real.log ((10:ℕ):ℝ) ∧ Real.log ((10:ℕ):ℝ) ≤ (((231/100):ℚ):ℝ) := by
  exact lognode 10 3 (23/10) (231/100) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms nodeq09
#print axioms nodelog09
end E34Cert
