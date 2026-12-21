import PanelCore
namespace E34Cert
open E34Moment FearlessSeriesBracket
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem nodeq06 : (((72367/100000):ℚ):ℝ) ≤ q C ((7:ℕ):ℝ) ∧ q C ((7:ℕ):ℝ) ≤ (((72369/100000):ℚ):ℝ) := by
  exact qnode 7 (72367/100000) (72369/100000) (by decide +kernel) (by decide +kernel)
theorem nodelog06 : (((97/50):ℚ):ℝ) ≤ Real.log ((7:ℕ):ℝ) ∧ Real.log ((7:ℕ):ℝ) ≤ (((39/20):ℚ):ℝ) := by
  exact lognode 7 2 (97/50) (39/20) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms nodeq06
#print axioms nodelog06
end E34Cert
