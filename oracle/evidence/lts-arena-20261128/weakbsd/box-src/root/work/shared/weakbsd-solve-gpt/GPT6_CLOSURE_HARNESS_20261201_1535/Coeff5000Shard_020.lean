import E2605FastOneDimAllCoefficients
/-! E2605 actual coefficient batch 1001..5000; shard 020.
All suggested integer values from independent untrusted CSV; each
is VERIFIED by Lean kernel reduction of the 1D Gaussian evaluator.
NO native_decide, no external proof assumptions. -/
namespace GPT6Coeff5000
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem coeff_3001 : GPT6FastE2605.fastE2605Coeff1D 3001 = (-102:ℤ) := by decide +kernel
theorem elliptic_coeff_3001 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3001 = (-102:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3001 (by decide)]
  exact coeff_3001
#print axioms elliptic_coeff_3001

theorem coeff_3009 : GPT6FastE2605.fastE2605Coeff1D 3009 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_3009 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3009 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3009 (by decide)]
  exact coeff_3009
#print axioms elliptic_coeff_3009

theorem coeff_3013 : GPT6FastE2605.fastE2605Coeff1D 3013 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_3013 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3013 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3013 (by decide)]
  exact coeff_3013
#print axioms elliptic_coeff_3013

theorem coeff_3017 : GPT6FastE2605.fastE2605Coeff1D 3017 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_3017 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3017 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3017 (by decide)]
  exact coeff_3017
#print axioms elliptic_coeff_3017

theorem coeff_3021 : GPT6FastE2605.fastE2605Coeff1D 3021 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_3021 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3021 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3021 (by decide)]
  exact coeff_3021
#print axioms elliptic_coeff_3021

theorem coeff_3029 : GPT6FastE2605.fastE2605Coeff1D 3029 = (156:ℤ) := by decide +kernel
theorem elliptic_coeff_3029 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3029 = (156:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3029 (by decide)]
  exact coeff_3029
#print axioms elliptic_coeff_3029

theorem coeff_3033 : GPT6FastE2605.fastE2605Coeff1D 3033 = (-54:ℤ) := by decide +kernel
theorem elliptic_coeff_3033 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3033 = (-54:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3033 (by decide)]
  exact coeff_3033
#print axioms elliptic_coeff_3033

theorem coeff_3037 : GPT6FastE2605.fastE2605Coeff1D 3037 = (22:ℤ) := by decide +kernel
theorem elliptic_coeff_3037 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3037 = (22:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3037 (by decide)]
  exact coeff_3037
#print axioms elliptic_coeff_3037

theorem coeff_3041 : GPT6FastE2605.fastE2605Coeff1D 3041 = (110:ℤ) := by decide +kernel
theorem elliptic_coeff_3041 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3041 = (110:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3041 (by decide)]
  exact coeff_3041
#print axioms elliptic_coeff_3041

theorem coeff_3049 : GPT6FastE2605.fastE2605Coeff1D 3049 = (-90:ℤ) := by decide +kernel
theorem elliptic_coeff_3049 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3049 = (-90:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3049 (by decide)]
  exact coeff_3049
#print axioms elliptic_coeff_3049

theorem coeff_3053 : GPT6FastE2605.fastE2605Coeff1D 3053 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_3053 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3053 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3053 (by decide)]
  exact coeff_3053
#print axioms elliptic_coeff_3053

theorem coeff_3057 : GPT6FastE2605.fastE2605Coeff1D 3057 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_3057 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3057 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3057 (by decide)]
  exact coeff_3057
#print axioms elliptic_coeff_3057

theorem coeff_3061 : GPT6FastE2605.fastE2605Coeff1D 3061 = (110:ℤ) := by decide +kernel
theorem elliptic_coeff_3061 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3061 = (110:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3061 (by decide)]
  exact coeff_3061
#print axioms elliptic_coeff_3061

theorem coeff_3069 : GPT6FastE2605.fastE2605Coeff1D 3069 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_3069 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3069 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3069 (by decide)]
  exact coeff_3069
#print axioms elliptic_coeff_3069

theorem coeff_3073 : GPT6FastE2605.fastE2605Coeff1D 3073 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_3073 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3073 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3073 (by decide)]
  exact coeff_3073
#print axioms elliptic_coeff_3073

theorem coeff_3077 : GPT6FastE2605.fastE2605Coeff1D 3077 = (36:ℤ) := by decide +kernel
theorem elliptic_coeff_3077 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3077 = (36:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3077 (by decide)]
  exact coeff_3077
#print axioms elliptic_coeff_3077

theorem coeff_3081 : GPT6FastE2605.fastE2605Coeff1D 3081 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_3081 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3081 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3081 (by decide)]
  exact coeff_3081
#print axioms elliptic_coeff_3081

theorem coeff_3089 : GPT6FastE2605.fastE2605Coeff1D 3089 = (-110:ℤ) := by decide +kernel
theorem elliptic_coeff_3089 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3089 = (-110:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3089 (by decide)]
  exact coeff_3089
#print axioms elliptic_coeff_3089

theorem coeff_3093 : GPT6FastE2605.fastE2605Coeff1D 3093 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_3093 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3093 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3093 (by decide)]
  exact coeff_3093
#print axioms elliptic_coeff_3093

theorem coeff_3097 : GPT6FastE2605.fastE2605Coeff1D 3097 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_3097 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3097 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3097 (by decide)]
  exact coeff_3097
#print axioms elliptic_coeff_3097

end GPT6Coeff5000
