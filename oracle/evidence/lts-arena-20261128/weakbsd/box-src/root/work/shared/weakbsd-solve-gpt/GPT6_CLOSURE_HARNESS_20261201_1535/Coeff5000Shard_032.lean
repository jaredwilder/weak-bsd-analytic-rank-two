import E2605FastOneDimAllCoefficients
/-! E2605 actual coefficient batch 1001..5000; shard 032.
All suggested integer values from independent untrusted CSV; each
is VERIFIED by Lean kernel reduction of the 1D Gaussian evaluator.
NO native_decide, no external proof assumptions. -/
namespace GPT6Coeff5000
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem coeff_4201 : GPT6FastE2605.fastE2605Coeff1D 4201 = (102:ℤ) := by decide +kernel
theorem elliptic_coeff_4201 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4201 = (102:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4201 (by decide)]
  exact coeff_4201
#print axioms elliptic_coeff_4201

theorem coeff_4209 : GPT6FastE2605.fastE2605Coeff1D 4209 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_4209 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4209 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4209 (by decide)]
  exact coeff_4209
#print axioms elliptic_coeff_4209

theorem coeff_4213 : GPT6FastE2605.fastE2605Coeff1D 4213 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_4213 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4213 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4213 (by decide)]
  exact coeff_4213
#print axioms elliptic_coeff_4213

theorem coeff_4217 : GPT6FastE2605.fastE2605Coeff1D 4217 = (22:ℤ) := by decide +kernel
theorem elliptic_coeff_4217 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4217 = (22:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4217 (by decide)]
  exact coeff_4217
#print axioms elliptic_coeff_4217

theorem coeff_4221 : GPT6FastE2605.fastE2605Coeff1D 4221 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_4221 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4221 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4221 (by decide)]
  exact coeff_4221
#print axioms elliptic_coeff_4221

theorem coeff_4229 : GPT6FastE2605.fastE2605Coeff1D 4229 = (130:ℤ) := by decide +kernel
theorem elliptic_coeff_4229 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4229 = (130:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4229 (by decide)]
  exact coeff_4229
#print axioms elliptic_coeff_4229

theorem coeff_4233 : GPT6FastE2605.fastE2605Coeff1D 4233 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_4233 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4233 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4233 (by decide)]
  exact coeff_4233
#print axioms elliptic_coeff_4233

theorem coeff_4237 : GPT6FastE2605.fastE2605Coeff1D 4237 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_4237 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4237 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4237 (by decide)]
  exact coeff_4237
#print axioms elliptic_coeff_4237

theorem coeff_4241 : GPT6FastE2605.fastE2605Coeff1D 4241 = (-130:ℤ) := by decide +kernel
theorem elliptic_coeff_4241 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4241 = (-130:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4241 (by decide)]
  exact coeff_4241
#print axioms elliptic_coeff_4241

theorem coeff_4249 : GPT6FastE2605.fastE2605Coeff1D 4249 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_4249 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4249 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4249 (by decide)]
  exact coeff_4249
#print axioms elliptic_coeff_4249

theorem coeff_4253 : GPT6FastE2605.fastE2605Coeff1D 4253 = (-106:ℤ) := by decide +kernel
theorem elliptic_coeff_4253 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4253 = (-106:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4253 (by decide)]
  exact coeff_4253
#print axioms elliptic_coeff_4253

theorem coeff_4257 : GPT6FastE2605.fastE2605Coeff1D 4257 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_4257 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4257 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4257 (by decide)]
  exact coeff_4257
#print axioms elliptic_coeff_4257

theorem coeff_4261 : GPT6FastE2605.fastE2605Coeff1D 4261 = (130:ℤ) := by decide +kernel
theorem elliptic_coeff_4261 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4261 = (130:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4261 (by decide)]
  exact coeff_4261
#print axioms elliptic_coeff_4261

theorem coeff_4269 : GPT6FastE2605.fastE2605Coeff1D 4269 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_4269 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4269 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4269 (by decide)]
  exact coeff_4269
#print axioms elliptic_coeff_4269

theorem coeff_4273 : GPT6FastE2605.fastE2605Coeff1D 4273 = (-114:ℤ) := by decide +kernel
theorem elliptic_coeff_4273 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4273 = (-114:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4273 (by decide)]
  exact coeff_4273
#print axioms elliptic_coeff_4273

theorem coeff_4277 : GPT6FastE2605.fastE2605Coeff1D 4277 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_4277 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4277 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4277 (by decide)]
  exact coeff_4277
#print axioms elliptic_coeff_4277

theorem coeff_4281 : GPT6FastE2605.fastE2605Coeff1D 4281 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_4281 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4281 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4281 (by decide)]
  exact coeff_4281
#print axioms elliptic_coeff_4281

theorem coeff_4289 : GPT6FastE2605.fastE2605Coeff1D 4289 = (130:ℤ) := by decide +kernel
theorem elliptic_coeff_4289 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4289 = (130:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4289 (by decide)]
  exact coeff_4289
#print axioms elliptic_coeff_4289

theorem coeff_4293 : GPT6FastE2605.fastE2605Coeff1D 4293 = (-126:ℤ) := by decide +kernel
theorem elliptic_coeff_4293 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4293 = (-126:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4293 (by decide)]
  exact coeff_4293
#print axioms elliptic_coeff_4293

theorem coeff_4297 : GPT6FastE2605.fastE2605Coeff1D 4297 = (-122:ℤ) := by decide +kernel
theorem elliptic_coeff_4297 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4297 = (-122:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4297 (by decide)]
  exact coeff_4297
#print axioms elliptic_coeff_4297

end GPT6Coeff5000
