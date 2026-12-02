import E2605FastOneDimAllCoefficients
/-! E2605 actual coefficient batch 1001..5000; shard 031.
All suggested integer values from independent untrusted CSV; each
is VERIFIED by Lean kernel reduction of the 1D Gaussian evaluator.
NO native_decide, no external proof assumptions. -/
namespace GPT6Coeff5000
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem coeff_4101 : GPT6FastE2605.fastE2605Coeff1D 4101 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_4101 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4101 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4101 (by decide)]
  exact coeff_4101
#print axioms elliptic_coeff_4101

theorem coeff_4109 : GPT6FastE2605.fastE2605Coeff1D 4109 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_4109 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4109 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4109 (by decide)]
  exact coeff_4109
#print axioms elliptic_coeff_4109

theorem coeff_4113 : GPT6FastE2605.fastE2605Coeff1D 4113 = (126:ℤ) := by decide +kernel
theorem elliptic_coeff_4113 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4113 = (126:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4113 (by decide)]
  exact coeff_4113
#print axioms elliptic_coeff_4113

theorem coeff_4117 : GPT6FastE2605.fastE2605Coeff1D 4117 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_4117 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4117 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4117 (by decide)]
  exact coeff_4117
#print axioms elliptic_coeff_4117

theorem coeff_4121 : GPT6FastE2605.fastE2605Coeff1D 4121 = (132:ℤ) := by decide +kernel
theorem elliptic_coeff_4121 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4121 = (132:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4121 (by decide)]
  exact coeff_4121
#print axioms elliptic_coeff_4121

theorem coeff_4129 : GPT6FastE2605.fastE2605Coeff1D 4129 = (46:ℤ) := by decide +kernel
theorem elliptic_coeff_4129 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4129 = (46:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4129 (by decide)]
  exact coeff_4129
#print axioms elliptic_coeff_4129

theorem coeff_4133 : GPT6FastE2605.fastE2605Coeff1D 4133 = (-34:ℤ) := by decide +kernel
theorem elliptic_coeff_4133 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4133 = (-34:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4133 (by decide)]
  exact coeff_4133
#print axioms elliptic_coeff_4133

theorem coeff_4137 : GPT6FastE2605.fastE2605Coeff1D 4137 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_4137 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4137 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4137 (by decide)]
  exact coeff_4137
#print axioms elliptic_coeff_4137

theorem coeff_4141 : GPT6FastE2605.fastE2605Coeff1D 4141 = (20:ℤ) := by decide +kernel
theorem elliptic_coeff_4141 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4141 = (20:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4141 (by decide)]
  exact coeff_4141
#print axioms elliptic_coeff_4141

theorem coeff_4149 : GPT6FastE2605.fastE2605Coeff1D 4149 = (114:ℤ) := by decide +kernel
theorem elliptic_coeff_4149 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4149 = (114:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4149 (by decide)]
  exact coeff_4149
#print axioms elliptic_coeff_4149

theorem coeff_4153 : GPT6FastE2605.fastE2605Coeff1D 4153 = (-86:ℤ) := by decide +kernel
theorem elliptic_coeff_4153 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4153 = (-86:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4153 (by decide)]
  exact coeff_4153
#print axioms elliptic_coeff_4153

theorem coeff_4157 : GPT6FastE2605.fastE2605Coeff1D 4157 = (-118:ℤ) := by decide +kernel
theorem elliptic_coeff_4157 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4157 = (-118:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4157 (by decide)]
  exact coeff_4157
#print axioms elliptic_coeff_4157

theorem coeff_4161 : GPT6FastE2605.fastE2605Coeff1D 4161 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_4161 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4161 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4161 (by decide)]
  exact coeff_4161
#print axioms elliptic_coeff_4161

theorem coeff_4169 : GPT6FastE2605.fastE2605Coeff1D 4169 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_4169 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4169 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4169 (by decide)]
  exact coeff_4169
#print axioms elliptic_coeff_4169

theorem coeff_4173 : GPT6FastE2605.fastE2605Coeff1D 4173 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_4173 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4173 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4173 (by decide)]
  exact coeff_4173
#print axioms elliptic_coeff_4173

theorem coeff_4177 : GPT6FastE2605.fastE2605Coeff1D 4177 = (-18:ℤ) := by decide +kernel
theorem elliptic_coeff_4177 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4177 = (-18:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4177 (by decide)]
  exact coeff_4177
#print axioms elliptic_coeff_4177

theorem coeff_4181 : GPT6FastE2605.fastE2605Coeff1D 4181 = (28:ℤ) := by decide +kernel
theorem elliptic_coeff_4181 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4181 = (28:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4181 (by decide)]
  exact coeff_4181
#print axioms elliptic_coeff_4181

theorem coeff_4189 : GPT6FastE2605.fastE2605Coeff1D 4189 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_4189 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4189 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4189 (by decide)]
  exact coeff_4189
#print axioms elliptic_coeff_4189

theorem coeff_4193 : GPT6FastE2605.fastE2605Coeff1D 4193 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_4193 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4193 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4193 (by decide)]
  exact coeff_4193
#print axioms elliptic_coeff_4193

theorem coeff_4197 : GPT6FastE2605.fastE2605Coeff1D 4197 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_4197 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4197 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4197 (by decide)]
  exact coeff_4197
#print axioms elliptic_coeff_4197

end GPT6Coeff5000
