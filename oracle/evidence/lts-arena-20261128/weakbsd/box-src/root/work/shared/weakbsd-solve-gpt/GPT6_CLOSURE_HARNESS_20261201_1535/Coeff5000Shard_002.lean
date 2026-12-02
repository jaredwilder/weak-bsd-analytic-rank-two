import E2605FastOneDimAllCoefficients
/-! E2605 actual coefficient batch 1001..5000; shard 002.
All suggested integer values from independent untrusted CSV; each
is VERIFIED by Lean kernel reduction of the 1D Gaussian evaluator.
NO native_decide, no external proof assumptions. -/
namespace GPT6Coeff5000
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem coeff_1201 : GPT6FastE2605.fastE2605Coeff1D 1201 = (-50:ℤ) := by decide +kernel
theorem elliptic_coeff_1201 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1201 = (-50:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1201 (by decide)]
  exact coeff_1201
#print axioms elliptic_coeff_1201

theorem coeff_1209 : GPT6FastE2605.fastE2605Coeff1D 1209 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1209 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1209 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1209 (by decide)]
  exact coeff_1209
#print axioms elliptic_coeff_1209

theorem coeff_1213 : GPT6FastE2605.fastE2605Coeff1D 1213 = (54:ℤ) := by decide +kernel
theorem elliptic_coeff_1213 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1213 = (54:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1213 (by decide)]
  exact coeff_1213
#print axioms elliptic_coeff_1213

theorem coeff_1217 : GPT6FastE2605.fastE2605Coeff1D 1217 = (-62:ℤ) := by decide +kernel
theorem elliptic_coeff_1217 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1217 = (-62:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1217 (by decide)]
  exact coeff_1217
#print axioms elliptic_coeff_1217

theorem coeff_1221 : GPT6FastE2605.fastE2605Coeff1D 1221 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1221 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1221 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1221 (by decide)]
  exact coeff_1221
#print axioms elliptic_coeff_1221

theorem coeff_1229 : GPT6FastE2605.fastE2605Coeff1D 1229 = (-70:ℤ) := by decide +kernel
theorem elliptic_coeff_1229 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1229 = (-70:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1229 (by decide)]
  exact coeff_1229
#print axioms elliptic_coeff_1229

theorem coeff_1233 : GPT6FastE2605.fastE2605Coeff1D 1233 = (66:ℤ) := by decide +kernel
theorem elliptic_coeff_1233 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1233 = (66:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1233 (by decide)]
  exact coeff_1233
#print axioms elliptic_coeff_1233

theorem coeff_1237 : GPT6FastE2605.fastE2605Coeff1D 1237 = (-18:ℤ) := by decide +kernel
theorem elliptic_coeff_1237 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1237 = (-18:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1237 (by decide)]
  exact coeff_1237
#print axioms elliptic_coeff_1237

theorem coeff_1241 : GPT6FastE2605.fastE2605Coeff1D 1241 = (-12:ℤ) := by decide +kernel
theorem elliptic_coeff_1241 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1241 = (-12:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1241 (by decide)]
  exact coeff_1241
#print axioms elliptic_coeff_1241

theorem coeff_1249 : GPT6FastE2605.fastE2605Coeff1D 1249 = (30:ℤ) := by decide +kernel
theorem elliptic_coeff_1249 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1249 = (30:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1249 (by decide)]
  exact coeff_1249
#print axioms elliptic_coeff_1249

theorem coeff_1253 : GPT6FastE2605.fastE2605Coeff1D 1253 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1253 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1253 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1253 (by decide)]
  exact coeff_1253
#print axioms elliptic_coeff_1253

theorem coeff_1257 : GPT6FastE2605.fastE2605Coeff1D 1257 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1257 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1257 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1257 (by decide)]
  exact coeff_1257
#print axioms elliptic_coeff_1257

theorem coeff_1261 : GPT6FastE2605.fastE2605Coeff1D 1261 = (108:ℤ) := by decide +kernel
theorem elliptic_coeff_1261 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1261 = (108:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1261 (by decide)]
  exact coeff_1261
#print axioms elliptic_coeff_1261

theorem coeff_1269 : GPT6FastE2605.fastE2605Coeff1D 1269 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1269 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1269 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1269 (by decide)]
  exact coeff_1269
#print axioms elliptic_coeff_1269

theorem coeff_1273 : GPT6FastE2605.fastE2605Coeff1D 1273 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1273 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1273 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1273 (by decide)]
  exact coeff_1273
#print axioms elliptic_coeff_1273

theorem coeff_1277 : GPT6FastE2605.fastE2605Coeff1D 1277 = (-22:ℤ) := by decide +kernel
theorem elliptic_coeff_1277 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1277 = (-22:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1277 (by decide)]
  exact coeff_1277
#print axioms elliptic_coeff_1277

theorem coeff_1281 : GPT6FastE2605.fastE2605Coeff1D 1281 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1281 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1281 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1281 (by decide)]
  exact coeff_1281
#print axioms elliptic_coeff_1281

theorem coeff_1289 : GPT6FastE2605.fastE2605Coeff1D 1289 = (70:ℤ) := by decide +kernel
theorem elliptic_coeff_1289 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1289 = (70:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1289 (by decide)]
  exact coeff_1289
#print axioms elliptic_coeff_1289

theorem coeff_1293 : GPT6FastE2605.fastE2605Coeff1D 1293 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1293 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1293 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1293 (by decide)]
  exact coeff_1293
#print axioms elliptic_coeff_1293

theorem coeff_1297 : GPT6FastE2605.fastE2605Coeff1D 1297 = (-2:ℤ) := by decide +kernel
theorem elliptic_coeff_1297 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1297 = (-2:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1297 (by decide)]
  exact coeff_1297
#print axioms elliptic_coeff_1297

end GPT6Coeff5000
