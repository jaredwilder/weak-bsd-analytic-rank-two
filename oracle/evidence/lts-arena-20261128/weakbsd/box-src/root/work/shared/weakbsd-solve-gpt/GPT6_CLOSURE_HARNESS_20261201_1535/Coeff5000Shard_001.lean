import E2605FastOneDimAllCoefficients
/-! E2605 actual coefficient batch 1001..5000; shard 001.
All suggested integer values from independent untrusted CSV; each
is VERIFIED by Lean kernel reduction of the 1D Gaussian evaluator.
NO native_decide, no external proof assumptions. -/
namespace GPT6Coeff5000
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem coeff_1101 : GPT6FastE2605.fastE2605Coeff1D 1101 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1101 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1101 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1101 (by decide)]
  exact coeff_1101
#print axioms elliptic_coeff_1101

theorem coeff_1109 : GPT6FastE2605.fastE2605Coeff1D 1109 = (50:ℤ) := by decide +kernel
theorem elliptic_coeff_1109 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1109 = (50:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1109 (by decide)]
  exact coeff_1109
#print axioms elliptic_coeff_1109

theorem coeff_1113 : GPT6FastE2605.fastE2605Coeff1D 1113 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1113 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1113 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1113 (by decide)]
  exact coeff_1113
#print axioms elliptic_coeff_1113

theorem coeff_1117 : GPT6FastE2605.fastE2605Coeff1D 1117 = (-42:ℤ) := by decide +kernel
theorem elliptic_coeff_1117 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1117 = (-42:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1117 (by decide)]
  exact coeff_1117
#print axioms elliptic_coeff_1117

theorem coeff_1121 : GPT6FastE2605.fastE2605Coeff1D 1121 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1121 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1121 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1121 (by decide)]
  exact coeff_1121
#print axioms elliptic_coeff_1121

theorem coeff_1129 : GPT6FastE2605.fastE2605Coeff1D 1129 = (54:ℤ) := by decide +kernel
theorem elliptic_coeff_1129 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1129 = (54:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1129 (by decide)]
  exact coeff_1129
#print axioms elliptic_coeff_1129

theorem coeff_1133 : GPT6FastE2605.fastE2605Coeff1D 1133 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1133 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1133 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1133 (by decide)]
  exact coeff_1133
#print axioms elliptic_coeff_1133

theorem coeff_1137 : GPT6FastE2605.fastE2605Coeff1D 1137 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1137 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1137 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1137 (by decide)]
  exact coeff_1137
#print axioms elliptic_coeff_1137

theorem coeff_1141 : GPT6FastE2605.fastE2605Coeff1D 1141 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1141 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1141 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1141 (by decide)]
  exact coeff_1141
#print axioms elliptic_coeff_1141

theorem coeff_1149 : GPT6FastE2605.fastE2605Coeff1D 1149 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1149 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1149 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1149 (by decide)]
  exact coeff_1149
#print axioms elliptic_coeff_1149

theorem coeff_1153 : GPT6FastE2605.fastE2605Coeff1D 1153 = (66:ℤ) := by decide +kernel
theorem elliptic_coeff_1153 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1153 = (66:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1153 (by decide)]
  exact coeff_1153
#print axioms elliptic_coeff_1153

theorem coeff_1157 : GPT6FastE2605.fastE2605Coeff1D 1157 = (60:ℤ) := by decide +kernel
theorem elliptic_coeff_1157 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1157 = (60:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1157 (by decide)]
  exact coeff_1157
#print axioms elliptic_coeff_1157

theorem coeff_1161 : GPT6FastE2605.fastE2605Coeff1D 1161 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1161 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1161 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1161 (by decide)]
  exact coeff_1161
#print axioms elliptic_coeff_1161

theorem coeff_1169 : GPT6FastE2605.fastE2605Coeff1D 1169 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1169 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1169 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1169 (by decide)]
  exact coeff_1169
#print axioms elliptic_coeff_1169

theorem coeff_1173 : GPT6FastE2605.fastE2605Coeff1D 1173 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1173 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1173 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1173 (by decide)]
  exact coeff_1173
#print axioms elliptic_coeff_1173

theorem coeff_1177 : GPT6FastE2605.fastE2605Coeff1D 1177 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1177 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1177 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1177 (by decide)]
  exact coeff_1177
#print axioms elliptic_coeff_1177

theorem coeff_1181 : GPT6FastE2605.fastE2605Coeff1D 1181 = (10:ℤ) := by decide +kernel
theorem elliptic_coeff_1181 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1181 = (10:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1181 (by decide)]
  exact coeff_1181
#print axioms elliptic_coeff_1181

theorem coeff_1189 : GPT6FastE2605.fastE2605Coeff1D 1189 = (100:ℤ) := by decide +kernel
theorem elliptic_coeff_1189 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1189 = (100:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1189 (by decide)]
  exact coeff_1189
#print axioms elliptic_coeff_1189

theorem coeff_1193 : GPT6FastE2605.fastE2605Coeff1D 1193 = (-26:ℤ) := by decide +kernel
theorem elliptic_coeff_1193 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1193 = (-26:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1193 (by decide)]
  exact coeff_1193
#print axioms elliptic_coeff_1193

theorem coeff_1197 : GPT6FastE2605.fastE2605Coeff1D 1197 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1197 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1197 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1197 (by decide)]
  exact coeff_1197
#print axioms elliptic_coeff_1197

end GPT6Coeff5000
