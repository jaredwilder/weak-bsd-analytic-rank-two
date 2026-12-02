import E2605FastOneDimAllCoefficients
/-!
SOLVE campaign: probe COMPUTATIONAL feasibility of the new kernel
verified single-axis 100000-coefficient evaluator. The values were
obtained independently using exact Python integer arithmetic, and each
one is proved by Lean decide rather than trusted.
-/
namespace GPT6FastE2605
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem fast_e2605_29 : fastE2605Coeff1D 29 = -10 := by decide +kernel
theorem fast_e2605_1009 : fastE2605Coeff1D 1009 = 30 := by decide +kernel
theorem fast_e2605_10001 : fastE2605Coeff1D 10001 = 132 := by decide +kernel
theorem fast_e2605_49993 : fastE2605Coeff1D 49993 = 426 := by decide +kernel
theorem fast_e2605_99997 : fastE2605Coeff1D 99997 = 342 := by decide +kernel

theorem actual_e2605_99997 : (FearlessSquarefreeAnalytic.W 2605).LFunction 99997 = 342 := by
  rw [actual_E2605_coefficient_equals_1D_sqrt_certificate 99997 (by decide)]
  exact fast_e2605_99997

#print axioms fast_e2605_99997
#print axioms actual_e2605_99997
end GPT6FastE2605
