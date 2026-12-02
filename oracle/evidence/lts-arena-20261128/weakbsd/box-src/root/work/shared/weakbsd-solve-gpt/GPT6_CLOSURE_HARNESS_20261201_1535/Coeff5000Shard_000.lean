import E2605FastOneDimAllCoefficients
/-! E2605 actual coefficient batch 1001..5000; shard 000.
All suggested integer values from independent untrusted CSV; each
is VERIFIED by Lean kernel reduction of the 1D Gaussian evaluator.
NO native_decide, no external proof assumptions. -/
namespace GPT6Coeff5000
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem coeff_1001 : GPT6FastE2605.fastE2605Coeff1D 1001 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1001 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1001 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1001 (by decide)]
  exact coeff_1001
#print axioms elliptic_coeff_1001

theorem coeff_1009 : GPT6FastE2605.fastE2605Coeff1D 1009 = (30:ℤ) := by decide +kernel
theorem elliptic_coeff_1009 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1009 = (30:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1009 (by decide)]
  exact coeff_1009
#print axioms elliptic_coeff_1009

theorem coeff_1013 : GPT6FastE2605.fastE2605Coeff1D 1013 = (-46:ℤ) := by decide +kernel
theorem elliptic_coeff_1013 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1013 = (-46:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1013 (by decide)]
  exact coeff_1013
#print axioms elliptic_coeff_1013

theorem coeff_1017 : GPT6FastE2605.fastE2605Coeff1D 1017 = (-42:ℤ) := by decide +kernel
theorem elliptic_coeff_1017 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1017 = (-42:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1017 (by decide)]
  exact coeff_1017
#print axioms elliptic_coeff_1017

theorem coeff_1021 : GPT6FastE2605.fastE2605Coeff1D 1021 = (22:ℤ) := by decide +kernel
theorem elliptic_coeff_1021 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1021 = (22:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1021 (by decide)]
  exact coeff_1021
#print axioms elliptic_coeff_1021

theorem coeff_1029 : GPT6FastE2605.fastE2605Coeff1D 1029 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1029 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1029 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1029 (by decide)]
  exact coeff_1029
#print axioms elliptic_coeff_1029

theorem coeff_1033 : GPT6FastE2605.fastE2605Coeff1D 1033 = (6:ℤ) := by decide +kernel
theorem elliptic_coeff_1033 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1033 = (6:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1033 (by decide)]
  exact coeff_1033
#print axioms elliptic_coeff_1033

theorem coeff_1037 : GPT6FastE2605.fastE2605Coeff1D 1037 = (20:ℤ) := by decide +kernel
theorem elliptic_coeff_1037 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1037 = (20:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1037 (by decide)]
  exact coeff_1037
#print axioms elliptic_coeff_1037

theorem coeff_1041 : GPT6FastE2605.fastE2605Coeff1D 1041 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1041 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1041 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1041 (by decide)]
  exact coeff_1041
#print axioms elliptic_coeff_1041

theorem coeff_1049 : GPT6FastE2605.fastE2605Coeff1D 1049 = (-10:ℤ) := by decide +kernel
theorem elliptic_coeff_1049 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1049 = (-10:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1049 (by decide)]
  exact coeff_1049
#print axioms elliptic_coeff_1049

theorem coeff_1053 : GPT6FastE2605.fastE2605Coeff1D 1053 = (-54:ℤ) := by decide +kernel
theorem elliptic_coeff_1053 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1053 = (-54:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1053 (by decide)]
  exact coeff_1053
#print axioms elliptic_coeff_1053

theorem coeff_1057 : GPT6FastE2605.fastE2605Coeff1D 1057 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1057 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1057 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1057 (by decide)]
  exact coeff_1057
#print axioms elliptic_coeff_1057

theorem coeff_1061 : GPT6FastE2605.fastE2605Coeff1D 1061 = (-62:ℤ) := by decide +kernel
theorem elliptic_coeff_1061 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1061 = (-62:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1061 (by decide)]
  exact coeff_1061
#print axioms elliptic_coeff_1061

theorem coeff_1069 : GPT6FastE2605.fastE2605Coeff1D 1069 = (26:ℤ) := by decide +kernel
theorem elliptic_coeff_1069 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1069 = (26:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1069 (by decide)]
  exact coeff_1069
#print axioms elliptic_coeff_1069

theorem coeff_1073 : GPT6FastE2605.fastE2605Coeff1D 1073 = (-20:ℤ) := by decide +kernel
theorem elliptic_coeff_1073 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1073 = (-20:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1073 (by decide)]
  exact coeff_1073
#print axioms elliptic_coeff_1073

theorem coeff_1077 : GPT6FastE2605.fastE2605Coeff1D 1077 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1077 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1077 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1077 (by decide)]
  exact coeff_1077
#print axioms elliptic_coeff_1077

theorem coeff_1081 : GPT6FastE2605.fastE2605Coeff1D 1081 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1081 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1081 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1081 (by decide)]
  exact coeff_1081
#print axioms elliptic_coeff_1081

theorem coeff_1089 : GPT6FastE2605.fastE2605Coeff1D 1089 = (33:ℤ) := by decide +kernel
theorem elliptic_coeff_1089 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1089 = (33:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1089 (by decide)]
  exact coeff_1089
#print axioms elliptic_coeff_1089

theorem coeff_1093 : GPT6FastE2605.fastE2605Coeff1D 1093 = (66:ℤ) := by decide +kernel
theorem elliptic_coeff_1093 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1093 = (66:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1093 (by decide)]
  exact coeff_1093
#print axioms elliptic_coeff_1093

theorem coeff_1097 : GPT6FastE2605.fastE2605Coeff1D 1097 = (-58:ℤ) := by decide +kernel
theorem elliptic_coeff_1097 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1097 = (-58:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1097 (by decide)]
  exact coeff_1097
#print axioms elliptic_coeff_1097

end GPT6Coeff5000
