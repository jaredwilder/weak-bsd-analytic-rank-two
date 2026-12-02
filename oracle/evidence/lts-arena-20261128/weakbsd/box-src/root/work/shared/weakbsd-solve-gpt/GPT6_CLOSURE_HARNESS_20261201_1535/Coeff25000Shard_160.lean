import E2605FastOneDimAllCoefficients
import CMInertZero
import E2605FastMul
import Coeff1000Shard_000
import Coeff1000Shard_001
import Coeff1000Shard_003
import Coeff1000Shard_007
import Coeff5000Shard_004
import Coeff5000Shard_008
import Coeff5000Shard_016
import Coeff5000Shard_017
/-! Genuine E2605 coefficient batch 5001..25000; shard 160.
Candidate integer values from independent UNTRUSTED CSV, but each
single actual LFunction coefficient equality independently kernel checked
via the certified one-dimensional Gaussian integer evaluator.
NO native_decide, no external proof assumptions. -/
namespace GPT6Coeff25000
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem coeff_24237 : GPT6FastE2605.fastE2605Coeff1D 24237 = (282:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 9 2693
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 24237 =
    GPT6FastE2605.fastE2605Coeff1D 9 *
    GPT6FastE2605.fastE2605Coeff1D 2693 at h
  rw [h, GPT6Coeff1000.coeff_9, GPT6Coeff5000.coeff_2693]
  norm_num
theorem elliptic_coeff_24237 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24237 = (282:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24237 (by decide)]
  exact coeff_24237
#print axioms elliptic_coeff_24237

theorem coeff_24241 : GPT6FastE2605.fastE2605Coeff1D 24241 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24241 7
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24241 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24241 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24241 (by decide)]
  exact coeff_24241
#print axioms elliptic_coeff_24241

theorem coeff_24249 : GPT6FastE2605.fastE2605Coeff1D 24249 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24249 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24249 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24249 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24249 (by decide)]
  exact coeff_24249
#print axioms elliptic_coeff_24249

theorem coeff_24253 : GPT6FastE2605.fastE2605Coeff1D 24253 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24253 79
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24253 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24253 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24253 (by decide)]
  exact coeff_24253
#print axioms elliptic_coeff_24253

theorem coeff_24257 : GPT6FastE2605.fastE2605Coeff1D 24257 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24257 127
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24257 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24257 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24257 (by decide)]
  exact coeff_24257
#print axioms elliptic_coeff_24257

theorem coeff_24261 : GPT6FastE2605.fastE2605Coeff1D 24261 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24261 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24261 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24261 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24261 (by decide)]
  exact coeff_24261
#print axioms elliptic_coeff_24261

theorem coeff_24269 : GPT6FastE2605.fastE2605Coeff1D 24269 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24269 7
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24269 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24269 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24269 (by decide)]
  exact coeff_24269
#print axioms elliptic_coeff_24269

theorem coeff_24273 : GPT6FastE2605.fastE2605Coeff1D 24273 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24273 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24273 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24273 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24273 (by decide)]
  exact coeff_24273
#print axioms elliptic_coeff_24273

theorem coeff_24277 : GPT6FastE2605.fastE2605Coeff1D 24277 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24277 11
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24277 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24277 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24277 (by decide)]
  exact coeff_24277
#print axioms elliptic_coeff_24277

theorem coeff_24281 : GPT6FastE2605.fastE2605Coeff1D 24281 = (310:ℤ) := by decide +kernel
theorem elliptic_coeff_24281 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24281 = (310:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24281 (by decide)]
  exact coeff_24281
#print axioms elliptic_coeff_24281

theorem coeff_24289 : GPT6FastE2605.fastE2605Coeff1D 24289 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24289 107
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24289 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24289 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24289 (by decide)]
  exact coeff_24289
#print axioms elliptic_coeff_24289

theorem coeff_24293 : GPT6FastE2605.fastE2605Coeff1D 24293 = (-92:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 17 1429
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 24293 =
    GPT6FastE2605.fastE2605Coeff1D 17 *
    GPT6FastE2605.fastE2605Coeff1D 1429 at h
  rw [h, GPT6Coeff1000.coeff_17, GPT6Coeff5000.coeff_1429]
  norm_num
theorem elliptic_coeff_24293 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24293 = (-92:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24293 (by decide)]
  exact coeff_24293
#print axioms elliptic_coeff_24293

theorem coeff_24297 : GPT6FastE2605.fastE2605Coeff1D 24297 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24297 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24297 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24297 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24297 (by decide)]
  exact coeff_24297
#print axioms elliptic_coeff_24297

theorem coeff_24301 : GPT6FastE2605.fastE2605Coeff1D 24301 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24301 19
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24301 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24301 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24301 (by decide)]
  exact coeff_24301
#print axioms elliptic_coeff_24301

theorem coeff_24309 : GPT6FastE2605.fastE2605Coeff1D 24309 = (36:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 9 2701
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 24309 =
    GPT6FastE2605.fastE2605Coeff1D 9 *
    GPT6FastE2605.fastE2605Coeff1D 2701 at h
  rw [h, GPT6Coeff1000.coeff_9, GPT6Coeff5000.coeff_2701]
  norm_num
theorem elliptic_coeff_24309 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24309 = (36:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24309 (by decide)]
  exact coeff_24309
#print axioms elliptic_coeff_24309

theorem coeff_24313 : GPT6FastE2605.fastE2605Coeff1D 24313 = (-460:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 41 593
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 24313 =
    GPT6FastE2605.fastE2605Coeff1D 41 *
    GPT6FastE2605.fastE2605Coeff1D 593 at h
  rw [h, GPT6Coeff1000.coeff_41, GPT6Coeff1000.coeff_593]
  norm_num
theorem elliptic_coeff_24313 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24313 = (-460:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24313 (by decide)]
  exact coeff_24313
#print axioms elliptic_coeff_24313

theorem coeff_24317 : GPT6FastE2605.fastE2605Coeff1D 24317 = (-298:ℤ) := by decide +kernel
theorem elliptic_coeff_24317 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24317 = (-298:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24317 (by decide)]
  exact coeff_24317
#print axioms elliptic_coeff_24317

theorem coeff_24321 : GPT6FastE2605.fastE2605Coeff1D 24321 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24321 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24321 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24321 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24321 (by decide)]
  exact coeff_24321
#print axioms elliptic_coeff_24321

theorem coeff_24329 : GPT6FastE2605.fastE2605Coeff1D 24329 = (70:ℤ) := by decide +kernel
theorem elliptic_coeff_24329 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24329 = (70:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24329 (by decide)]
  exact coeff_24329
#print axioms elliptic_coeff_24329

theorem coeff_24333 : GPT6FastE2605.fastE2605Coeff1D 24333 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24333 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24333 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24333 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24333 (by decide)]
  exact coeff_24333
#print axioms elliptic_coeff_24333

theorem coeff_24337 : GPT6FastE2605.fastE2605Coeff1D 24337 = (2:ℤ) := by decide +kernel
theorem elliptic_coeff_24337 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24337 = (2:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24337 (by decide)]
  exact coeff_24337
#print axioms elliptic_coeff_24337

theorem coeff_24341 : GPT6FastE2605.fastE2605Coeff1D 24341 = (-60:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 101 241
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 24341 =
    GPT6FastE2605.fastE2605Coeff1D 101 *
    GPT6FastE2605.fastE2605Coeff1D 241 at h
  rw [h, GPT6Coeff1000.coeff_101, GPT6Coeff1000.coeff_241]
  norm_num
theorem elliptic_coeff_24341 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24341 = (-60:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24341 (by decide)]
  exact coeff_24341
#print axioms elliptic_coeff_24341

theorem coeff_24349 : GPT6FastE2605.fastE2605Coeff1D 24349 = (396:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 13 1873
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 24349 =
    GPT6FastE2605.fastE2605Coeff1D 13 *
    GPT6FastE2605.fastE2605Coeff1D 1873 at h
  rw [h, GPT6Coeff1000.coeff_13, GPT6Coeff5000.coeff_1873]
  norm_num
theorem elliptic_coeff_24349 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24349 = (396:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24349 (by decide)]
  exact coeff_24349
#print axioms elliptic_coeff_24349

theorem coeff_24353 : GPT6FastE2605.fastE2605Coeff1D 24353 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24353 7
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24353 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24353 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24353 (by decide)]
  exact coeff_24353
#print axioms elliptic_coeff_24353

end GPT6Coeff25000
