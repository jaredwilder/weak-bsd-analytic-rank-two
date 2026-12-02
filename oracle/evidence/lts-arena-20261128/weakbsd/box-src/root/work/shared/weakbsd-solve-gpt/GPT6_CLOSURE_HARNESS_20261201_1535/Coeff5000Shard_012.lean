import E2605FastOneDimAllCoefficients
/-! E2605 actual coefficient batch 1001..5000; shard 012.
All suggested integer values from independent untrusted CSV; each
is VERIFIED by Lean kernel reduction of the 1D Gaussian evaluator.
NO native_decide, no external proof assumptions. -/
namespace GPT6Coeff5000
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem coeff_2201 : GPT6FastE2605.fastE2605Coeff1D 2201 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_2201 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2201 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2201 (by decide)]
  exact coeff_2201
#print axioms elliptic_coeff_2201

theorem coeff_2209 : GPT6FastE2605.fastE2605Coeff1D 2209 = (-47:ℤ) := by decide +kernel
theorem elliptic_coeff_2209 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2209 = (-47:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2209 (by decide)]
  exact coeff_2209
#print axioms elliptic_coeff_2209

theorem coeff_2213 : GPT6FastE2605.fastE2605Coeff1D 2213 = (-94:ℤ) := by decide +kernel
theorem elliptic_coeff_2213 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2213 = (-94:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2213 (by decide)]
  exact coeff_2213
#print axioms elliptic_coeff_2213

theorem coeff_2217 : GPT6FastE2605.fastE2605Coeff1D 2217 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_2217 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2217 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2217 (by decide)]
  exact coeff_2217
#print axioms elliptic_coeff_2217

theorem coeff_2221 : GPT6FastE2605.fastE2605Coeff1D 2221 = (90:ℤ) := by decide +kernel
theorem elliptic_coeff_2221 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2221 = (90:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2221 (by decide)]
  exact coeff_2221
#print axioms elliptic_coeff_2221

theorem coeff_2229 : GPT6FastE2605.fastE2605Coeff1D 2229 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_2229 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2229 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2229 (by decide)]
  exact coeff_2229
#print axioms elliptic_coeff_2229

theorem coeff_2233 : GPT6FastE2605.fastE2605Coeff1D 2233 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_2233 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2233 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2233 (by decide)]
  exact coeff_2233
#print axioms elliptic_coeff_2233

theorem coeff_2237 : GPT6FastE2605.fastE2605Coeff1D 2237 = (22:ℤ) := by decide +kernel
theorem elliptic_coeff_2237 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2237 = (22:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2237 (by decide)]
  exact coeff_2237
#print axioms elliptic_coeff_2237

theorem coeff_2241 : GPT6FastE2605.fastE2605Coeff1D 2241 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_2241 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2241 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2241 (by decide)]
  exact coeff_2241
#print axioms elliptic_coeff_2241

theorem coeff_2249 : GPT6FastE2605.fastE2605Coeff1D 2249 = (156:ℤ) := by decide +kernel
theorem elliptic_coeff_2249 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2249 = (156:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2249 (by decide)]
  exact coeff_2249
#print axioms elliptic_coeff_2249

theorem coeff_2253 : GPT6FastE2605.fastE2605Coeff1D 2253 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_2253 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2253 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2253 (by decide)]
  exact coeff_2253
#print axioms elliptic_coeff_2253

theorem coeff_2257 : GPT6FastE2605.fastE2605Coeff1D 2257 = (20:ℤ) := by decide +kernel
theorem elliptic_coeff_2257 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2257 = (20:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2257 (by decide)]
  exact coeff_2257
#print axioms elliptic_coeff_2257

theorem coeff_2261 : GPT6FastE2605.fastE2605Coeff1D 2261 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_2261 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2261 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2261 (by decide)]
  exact coeff_2261
#print axioms elliptic_coeff_2261

theorem coeff_2269 : GPT6FastE2605.fastE2605Coeff1D 2269 = (-74:ℤ) := by decide +kernel
theorem elliptic_coeff_2269 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2269 = (-74:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2269 (by decide)]
  exact coeff_2269
#print axioms elliptic_coeff_2269

theorem coeff_2273 : GPT6FastE2605.fastE2605Coeff1D 2273 = (94:ℤ) := by decide +kernel
theorem elliptic_coeff_2273 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2273 = (94:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2273 (by decide)]
  exact coeff_2273
#print axioms elliptic_coeff_2273

theorem coeff_2277 : GPT6FastE2605.fastE2605Coeff1D 2277 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_2277 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2277 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2277 (by decide)]
  exact coeff_2277
#print axioms elliptic_coeff_2277

theorem coeff_2281 : GPT6FastE2605.fastE2605Coeff1D 2281 = (90:ℤ) := by decide +kernel
theorem elliptic_coeff_2281 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2281 = (90:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2281 (by decide)]
  exact coeff_2281
#print axioms elliptic_coeff_2281

theorem coeff_2289 : GPT6FastE2605.fastE2605Coeff1D 2289 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_2289 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2289 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2289 (by decide)]
  exact coeff_2289
#print axioms elliptic_coeff_2289

theorem coeff_2293 : GPT6FastE2605.fastE2605Coeff1D 2293 = (46:ℤ) := by decide +kernel
theorem elliptic_coeff_2293 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2293 = (46:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2293 (by decide)]
  exact coeff_2293
#print axioms elliptic_coeff_2293

theorem coeff_2297 : GPT6FastE2605.fastE2605Coeff1D 2297 = (-38:ℤ) := by decide +kernel
theorem elliptic_coeff_2297 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2297 = (-38:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2297 (by decide)]
  exact coeff_2297
#print axioms elliptic_coeff_2297

end GPT6Coeff5000
