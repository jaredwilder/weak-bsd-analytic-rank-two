import E2605FastOneDimAllCoefficients
import CMInertZero
import E2605FastMul
import Coeff1000Shard_000
import Coeff1000Shard_005
import Coeff1000Shard_009
import Coeff5000Shard_007
/-! Genuine E2605 coefficient batch 5001..25000; shard 144.
Candidate integer values from independent UNTRUSTED CSV, but each
single actual LFunction coefficient equality independently kernel checked
via the certified one-dimensional Gaussian integer evaluator.
NO native_decide, no external proof assumptions. -/
namespace GPT6Coeff25000
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem coeff_22317 : GPT6FastE2605.fastE2605Coeff1D 22317 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22317 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22317 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22317 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22317 (by decide)]
  exact coeff_22317
#print axioms elliptic_coeff_22317

theorem coeff_22321 : GPT6FastE2605.fastE2605Coeff1D 22321 = (24:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 13 1717
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 22321 =
    GPT6FastE2605.fastE2605Coeff1D 13 *
    GPT6FastE2605.fastE2605Coeff1D 1717 at h
  rw [h, GPT6Coeff1000.coeff_13, GPT6Coeff5000.coeff_1717]
  norm_num
theorem elliptic_coeff_22321 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22321 = (24:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22321 (by decide)]
  exact coeff_22321
#print axioms elliptic_coeff_22321

theorem coeff_22329 : GPT6FastE2605.fastE2605Coeff1D 22329 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22329 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22329 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22329 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22329 (by decide)]
  exact coeff_22329
#print axioms elliptic_coeff_22329

theorem coeff_22333 : GPT6FastE2605.fastE2605Coeff1D 22333 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22333 23
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22333 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22333 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22333 (by decide)]
  exact coeff_22333
#print axioms elliptic_coeff_22333

theorem coeff_22337 : GPT6FastE2605.fastE2605Coeff1D 22337 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22337 7
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22337 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22337 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22337 (by decide)]
  exact coeff_22337
#print axioms elliptic_coeff_22337

theorem coeff_22341 : GPT6FastE2605.fastE2605Coeff1D 22341 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22341 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22341 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22341 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22341 (by decide)]
  exact coeff_22341
#print axioms elliptic_coeff_22341

theorem coeff_22349 : GPT6FastE2605.fastE2605Coeff1D 22349 = (250:ℤ) := by decide +kernel
theorem elliptic_coeff_22349 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22349 = (250:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22349 (by decide)]
  exact coeff_22349
#print axioms elliptic_coeff_22349

theorem coeff_22353 : GPT6FastE2605.fastE2605Coeff1D 22353 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22353 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22353 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22353 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22353 (by decide)]
  exact coeff_22353
#print axioms elliptic_coeff_22353

theorem coeff_22357 : GPT6FastE2605.fastE2605Coeff1D 22357 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22357 79
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22357 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22357 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22357 (by decide)]
  exact coeff_22357
#print axioms elliptic_coeff_22357

theorem coeff_22361 : GPT6FastE2605.fastE2605Coeff1D 22361 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22361 59
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22361 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22361 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22361 (by decide)]
  exact coeff_22361
#print axioms elliptic_coeff_22361

theorem coeff_22369 : GPT6FastE2605.fastE2605Coeff1D 22369 = (-274:ℤ) := by decide +kernel
theorem elliptic_coeff_22369 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22369 = (-274:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22369 (by decide)]
  exact coeff_22369
#print axioms elliptic_coeff_22369

theorem coeff_22373 : GPT6FastE2605.fastE2605Coeff1D 22373 = (-132:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 13 1721
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 22373 =
    GPT6FastE2605.fastE2605Coeff1D 13 *
    GPT6FastE2605.fastE2605Coeff1D 1721 at h
  rw [h, GPT6Coeff1000.coeff_13, GPT6Coeff5000.coeff_1721]
  norm_num
theorem elliptic_coeff_22373 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22373 = (-132:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22373 (by decide)]
  exact coeff_22373
#print axioms elliptic_coeff_22373

theorem coeff_22377 : GPT6FastE2605.fastE2605Coeff1D 22377 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22377 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22377 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22377 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22377 (by decide)]
  exact coeff_22377
#print axioms elliptic_coeff_22377

theorem coeff_22381 : GPT6FastE2605.fastE2605Coeff1D 22381 = (-282:ℤ) := by decide +kernel
theorem elliptic_coeff_22381 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22381 = (-282:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22381 (by decide)]
  exact coeff_22381
#print axioms elliptic_coeff_22381

theorem coeff_22389 : GPT6FastE2605.fastE2605Coeff1D 22389 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22389 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22389 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22389 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22389 (by decide)]
  exact coeff_22389
#print axioms elliptic_coeff_22389

theorem coeff_22393 : GPT6FastE2605.fastE2605Coeff1D 22393 = (294:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 49 457
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 22393 =
    GPT6FastE2605.fastE2605Coeff1D 49 *
    GPT6FastE2605.fastE2605Coeff1D 457 at h
  rw [h, GPT6Coeff1000.coeff_49, GPT6Coeff1000.coeff_457]
  norm_num
theorem elliptic_coeff_22393 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22393 = (294:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22393 (by decide)]
  exact coeff_22393
#print axioms elliptic_coeff_22393

theorem coeff_22397 : GPT6FastE2605.fastE2605Coeff1D 22397 = (-298:ℤ) := by decide +kernel
theorem elliptic_coeff_22397 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22397 = (-298:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22397 (by decide)]
  exact coeff_22397
#print axioms elliptic_coeff_22397

theorem coeff_22401 : GPT6FastE2605.fastE2605Coeff1D 22401 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22401 19
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22401 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22401 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22401 (by decide)]
  exact coeff_22401
#print axioms elliptic_coeff_22401

theorem coeff_22409 : GPT6FastE2605.fastE2605Coeff1D 22409 = (-106:ℤ) := by decide +kernel
theorem elliptic_coeff_22409 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22409 = (-106:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22409 (by decide)]
  exact coeff_22409
#print axioms elliptic_coeff_22409

theorem coeff_22413 : GPT6FastE2605.fastE2605Coeff1D 22413 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22413 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22413 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22413 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22413 (by decide)]
  exact coeff_22413
#print axioms elliptic_coeff_22413

theorem coeff_22417 : GPT6FastE2605.fastE2605Coeff1D 22417 = (340:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 29 773
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 22417 =
    GPT6FastE2605.fastE2605Coeff1D 29 *
    GPT6FastE2605.fastE2605Coeff1D 773 at h
  rw [h, GPT6Coeff1000.coeff_29, GPT6Coeff1000.coeff_773]
  norm_num
theorem elliptic_coeff_22417 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22417 = (340:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22417 (by decide)]
  exact coeff_22417
#print axioms elliptic_coeff_22417

theorem coeff_22421 : GPT6FastE2605.fastE2605Coeff1D 22421 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22421 7
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22421 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22421 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22421 (by decide)]
  exact coeff_22421
#print axioms elliptic_coeff_22421

theorem coeff_22429 : GPT6FastE2605.fastE2605Coeff1D 22429 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22429 11
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22429 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22429 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22429 (by decide)]
  exact coeff_22429
#print axioms elliptic_coeff_22429

theorem coeff_22433 : GPT6FastE2605.fastE2605Coeff1D 22433 = (-46:ℤ) := by decide +kernel
theorem elliptic_coeff_22433 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22433 = (-46:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22433 (by decide)]
  exact coeff_22433
#print axioms elliptic_coeff_22433

end GPT6Coeff25000
