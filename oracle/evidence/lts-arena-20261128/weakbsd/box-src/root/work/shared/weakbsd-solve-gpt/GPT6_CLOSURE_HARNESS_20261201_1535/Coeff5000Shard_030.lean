import E2605FastOneDimAllCoefficients
/-! E2605 actual coefficient batch 1001..5000; shard 030.
All suggested integer values from independent untrusted CSV; each
is VERIFIED by Lean kernel reduction of the 1D Gaussian evaluator.
NO native_decide, no external proof assumptions. -/
namespace GPT6Coeff5000
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem coeff_4001 : GPT6FastE2605.fastE2605Coeff1D 4001 = (-98:ℤ) := by decide +kernel
theorem elliptic_coeff_4001 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4001 = (-98:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4001 (by decide)]
  exact coeff_4001
#print axioms elliptic_coeff_4001

theorem coeff_4009 : GPT6FastE2605.fastE2605Coeff1D 4009 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_4009 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4009 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4009 (by decide)]
  exact coeff_4009
#print axioms elliptic_coeff_4009

theorem coeff_4013 : GPT6FastE2605.fastE2605Coeff1D 4013 = (26:ℤ) := by decide +kernel
theorem elliptic_coeff_4013 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4013 = (26:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4013 (by decide)]
  exact coeff_4013
#print axioms elliptic_coeff_4013

theorem coeff_4017 : GPT6FastE2605.fastE2605Coeff1D 4017 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_4017 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4017 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4017 (by decide)]
  exact coeff_4017
#print axioms elliptic_coeff_4017

theorem coeff_4021 : GPT6FastE2605.fastE2605Coeff1D 4021 = (-78:ℤ) := by decide +kernel
theorem elliptic_coeff_4021 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4021 = (-78:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4021 (by decide)]
  exact coeff_4021
#print axioms elliptic_coeff_4021

theorem coeff_4029 : GPT6FastE2605.fastE2605Coeff1D 4029 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_4029 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4029 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4029 (by decide)]
  exact coeff_4029
#print axioms elliptic_coeff_4029

theorem coeff_4033 : GPT6FastE2605.fastE2605Coeff1D 4033 = (-12:ℤ) := by decide +kernel
theorem elliptic_coeff_4033 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4033 = (-12:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4033 (by decide)]
  exact coeff_4033
#print axioms elliptic_coeff_4033

theorem coeff_4037 : GPT6FastE2605.fastE2605Coeff1D 4037 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_4037 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4037 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4037 (by decide)]
  exact coeff_4037
#print axioms elliptic_coeff_4037

theorem coeff_4041 : GPT6FastE2605.fastE2605Coeff1D 4041 = (42:ℤ) := by decide +kernel
theorem elliptic_coeff_4041 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4041 = (42:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4041 (by decide)]
  exact coeff_4041
#print axioms elliptic_coeff_4041

theorem coeff_4049 : GPT6FastE2605.fastE2605Coeff1D 4049 = (-110:ℤ) := by decide +kernel
theorem elliptic_coeff_4049 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4049 = (-110:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4049 (by decide)]
  exact coeff_4049
#print axioms elliptic_coeff_4049

theorem coeff_4053 : GPT6FastE2605.fastE2605Coeff1D 4053 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_4053 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4053 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4053 (by decide)]
  exact coeff_4053
#print axioms elliptic_coeff_4053

theorem coeff_4057 : GPT6FastE2605.fastE2605Coeff1D 4057 = (-118:ℤ) := by decide +kernel
theorem elliptic_coeff_4057 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4057 = (-118:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4057 (by decide)]
  exact coeff_4057
#print axioms elliptic_coeff_4057

theorem coeff_4061 : GPT6FastE2605.fastE2605Coeff1D 4061 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_4061 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4061 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4061 (by decide)]
  exact coeff_4061
#print axioms elliptic_coeff_4061

theorem coeff_4069 : GPT6FastE2605.fastE2605Coeff1D 4069 = (156:ℤ) := by decide +kernel
theorem elliptic_coeff_4069 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4069 = (156:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4069 (by decide)]
  exact coeff_4069
#print axioms elliptic_coeff_4069

theorem coeff_4073 : GPT6FastE2605.fastE2605Coeff1D 4073 = (74:ℤ) := by decide +kernel
theorem elliptic_coeff_4073 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4073 = (74:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4073 (by decide)]
  exact coeff_4073
#print axioms elliptic_coeff_4073

theorem coeff_4077 : GPT6FastE2605.fastE2605Coeff1D 4077 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_4077 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4077 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4077 (by decide)]
  exact coeff_4077
#print axioms elliptic_coeff_4077

theorem coeff_4081 : GPT6FastE2605.fastE2605Coeff1D 4081 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_4081 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4081 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4081 (by decide)]
  exact coeff_4081
#print axioms elliptic_coeff_4081

theorem coeff_4089 : GPT6FastE2605.fastE2605Coeff1D 4089 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_4089 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4089 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4089 (by decide)]
  exact coeff_4089
#print axioms elliptic_coeff_4089

theorem coeff_4093 : GPT6FastE2605.fastE2605Coeff1D 4093 = (54:ℤ) := by decide +kernel
theorem elliptic_coeff_4093 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4093 = (54:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4093 (by decide)]
  exact coeff_4093
#print axioms elliptic_coeff_4093

theorem coeff_4097 : GPT6FastE2605.fastE2605Coeff1D 4097 = (60:ℤ) := by decide +kernel
theorem elliptic_coeff_4097 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4097 = (60:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4097 (by decide)]
  exact coeff_4097
#print axioms elliptic_coeff_4097

end GPT6Coeff5000
