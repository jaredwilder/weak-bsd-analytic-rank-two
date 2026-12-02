import E2605FastOneDimAllCoefficients
import CMInertZero
import E2605FastMul
import Coeff1000Shard_000
import Coeff1000Shard_001
import Coeff1000Shard_002
import Coeff1000Shard_005
import Coeff1000Shard_007
import Coeff1000Shard_009
import Coeff5000Shard_007
import Coeff5000Shard_014
/-! Genuine E2605 coefficient batch 5001..25000; shard 143.
Candidate integer values from independent UNTRUSTED CSV, but each
single actual LFunction coefficient equality independently kernel checked
via the certified one-dimensional Gaussian integer evaluator.
NO native_decide, no external proof assumptions. -/
namespace GPT6Coeff25000
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem coeff_22197 : GPT6FastE2605.fastE2605Coeff1D 22197 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22197 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22197 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22197 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22197 (by decide)]
  exact coeff_22197
#print axioms elliptic_coeff_22197

theorem coeff_22201 : GPT6FastE2605.fastE2605Coeff1D 22201 = (47:ℤ) := by decide +kernel
theorem elliptic_coeff_22201 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22201 = (47:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22201 (by decide)]
  exact coeff_22201
#print axioms elliptic_coeff_22201

theorem coeff_22209 : GPT6FastE2605.fastE2605Coeff1D 22209 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22209 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22209 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22209 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22209 (by decide)]
  exact coeff_22209
#print axioms elliptic_coeff_22209

theorem coeff_22213 : GPT6FastE2605.fastE2605Coeff1D 22213 = (540:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 97 229
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 22213 =
    GPT6FastE2605.fastE2605Coeff1D 97 *
    GPT6FastE2605.fastE2605Coeff1D 229 at h
  rw [h, GPT6Coeff1000.coeff_97, GPT6Coeff1000.coeff_229]
  norm_num
theorem elliptic_coeff_22213 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22213 = (540:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22213 (by decide)]
  exact coeff_22213
#print axioms elliptic_coeff_22213

theorem coeff_22217 : GPT6FastE2605.fastE2605Coeff1D 22217 = (420:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 13 1709
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 22217 =
    GPT6FastE2605.fastE2605Coeff1D 13 *
    GPT6FastE2605.fastE2605Coeff1D 1709 at h
  rw [h, GPT6Coeff1000.coeff_13, GPT6Coeff5000.coeff_1709]
  norm_num
theorem elliptic_coeff_22217 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22217 = (420:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22217 (by decide)]
  exact coeff_22217
#print axioms elliptic_coeff_22217

theorem coeff_22221 : GPT6FastE2605.fastE2605Coeff1D 22221 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22221 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22221 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22221 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22221 (by decide)]
  exact coeff_22221
#print axioms elliptic_coeff_22221

theorem coeff_22229 : GPT6FastE2605.fastE2605Coeff1D 22229 = (146:ℤ) := by decide +kernel
theorem elliptic_coeff_22229 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22229 = (146:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22229 (by decide)]
  exact coeff_22229
#print axioms elliptic_coeff_22229

theorem coeff_22233 : GPT6FastE2605.fastE2605Coeff1D 22233 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22233 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22233 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22233 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22233 (by decide)]
  exact coeff_22233
#print axioms elliptic_coeff_22233

theorem coeff_22237 : GPT6FastE2605.fastE2605Coeff1D 22237 = (20:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 37 601
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 22237 =
    GPT6FastE2605.fastE2605Coeff1D 37 *
    GPT6FastE2605.fastE2605Coeff1D 601 at h
  rw [h, GPT6Coeff1000.coeff_37, GPT6Coeff1000.coeff_601]
  norm_num
theorem elliptic_coeff_22237 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22237 = (20:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22237 (by decide)]
  exact coeff_22237
#print axioms elliptic_coeff_22237

theorem coeff_22241 : GPT6FastE2605.fastE2605Coeff1D 22241 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22241 23
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22241 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22241 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22241 (by decide)]
  exact coeff_22241
#print axioms elliptic_coeff_22241

theorem coeff_22249 : GPT6FastE2605.fastE2605Coeff1D 22249 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22249 19
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22249 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22249 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22249 (by decide)]
  exact coeff_22249
#print axioms elliptic_coeff_22249

theorem coeff_22253 : GPT6FastE2605.fastE2605Coeff1D 22253 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22253 7
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22253 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22253 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22253 (by decide)]
  exact coeff_22253
#print axioms elliptic_coeff_22253

theorem coeff_22257 : GPT6FastE2605.fastE2605Coeff1D 22257 = (-78:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 9 2473
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 22257 =
    GPT6FastE2605.fastE2605Coeff1D 9 *
    GPT6FastE2605.fastE2605Coeff1D 2473 at h
  rw [h, GPT6Coeff1000.coeff_9, GPT6Coeff5000.coeff_2473]
  norm_num
theorem elliptic_coeff_22257 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22257 = (-78:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22257 (by decide)]
  exact coeff_22257
#print axioms elliptic_coeff_22257

theorem coeff_22261 : GPT6FastE2605.fastE2605Coeff1D 22261 = (28:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 113 197
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 22261 =
    GPT6FastE2605.fastE2605Coeff1D 113 *
    GPT6FastE2605.fastE2605Coeff1D 197 at h
  rw [h, GPT6Coeff1000.coeff_113, GPT6Coeff1000.coeff_197]
  norm_num
theorem elliptic_coeff_22261 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22261 = (28:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22261 (by decide)]
  exact coeff_22261
#print axioms elliptic_coeff_22261

theorem coeff_22269 : GPT6FastE2605.fastE2605Coeff1D 22269 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22269 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22269 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22269 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22269 (by decide)]
  exact coeff_22269
#print axioms elliptic_coeff_22269

theorem coeff_22273 : GPT6FastE2605.fastE2605Coeff1D 22273 = (206:ℤ) := by decide +kernel
theorem elliptic_coeff_22273 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22273 = (206:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22273 (by decide)]
  exact coeff_22273
#print axioms elliptic_coeff_22273

theorem coeff_22277 : GPT6FastE2605.fastE2605Coeff1D 22277 = (62:ℤ) := by decide +kernel
theorem elliptic_coeff_22277 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22277 = (62:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22277 (by decide)]
  exact coeff_22277
#print axioms elliptic_coeff_22277

theorem coeff_22281 : GPT6FastE2605.fastE2605Coeff1D 22281 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22281 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22281 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22281 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22281 (by decide)]
  exact coeff_22281
#print axioms elliptic_coeff_22281

theorem coeff_22289 : GPT6FastE2605.fastE2605Coeff1D 22289 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22289 31
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22289 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22289 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22289 (by decide)]
  exact coeff_22289
#print axioms elliptic_coeff_22289

theorem coeff_22293 : GPT6FastE2605.fastE2605Coeff1D 22293 = (114:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 9 2477
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 22293 =
    GPT6FastE2605.fastE2605Coeff1D 9 *
    GPT6FastE2605.fastE2605Coeff1D 2477 at h
  rw [h, GPT6Coeff1000.coeff_9, GPT6Coeff5000.coeff_2477]
  norm_num
theorem elliptic_coeff_22293 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22293 = (114:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22293 (by decide)]
  exact coeff_22293
#print axioms elliptic_coeff_22293

theorem coeff_22297 : GPT6FastE2605.fastE2605Coeff1D 22297 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22297 11
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22297 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22297 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22297 (by decide)]
  exact coeff_22297
#print axioms elliptic_coeff_22297

theorem coeff_22301 : GPT6FastE2605.fastE2605Coeff1D 22301 = (-500:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 29 769
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 22301 =
    GPT6FastE2605.fastE2605Coeff1D 29 *
    GPT6FastE2605.fastE2605Coeff1D 769 at h
  rw [h, GPT6Coeff1000.coeff_29, GPT6Coeff1000.coeff_769]
  norm_num
theorem elliptic_coeff_22301 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22301 = (-500:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22301 (by decide)]
  exact coeff_22301
#print axioms elliptic_coeff_22301

theorem coeff_22309 : GPT6FastE2605.fastE2605Coeff1D 22309 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22309 7
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22309 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22309 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22309 (by decide)]
  exact coeff_22309
#print axioms elliptic_coeff_22309

theorem coeff_22313 : GPT6FastE2605.fastE2605Coeff1D 22313 = (-420:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 53 421
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 22313 =
    GPT6FastE2605.fastE2605Coeff1D 53 *
    GPT6FastE2605.fastE2605Coeff1D 421 at h
  rw [h, GPT6Coeff1000.coeff_53, GPT6Coeff1000.coeff_421]
  norm_num
theorem elliptic_coeff_22313 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22313 = (-420:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22313 (by decide)]
  exact coeff_22313
#print axioms elliptic_coeff_22313

end GPT6Coeff25000
