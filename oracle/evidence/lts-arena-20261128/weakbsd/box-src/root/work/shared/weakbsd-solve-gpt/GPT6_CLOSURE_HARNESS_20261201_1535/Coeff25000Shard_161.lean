import E2605FastOneDimAllCoefficients
import CMInertZero
import E2605FastMul
import Coeff1000Shard_000
import Coeff1000Shard_005
import Coeff1000Shard_008
import Coeff5000Shard_004
import Coeff5000Shard_008
import Coeff5000Shard_017
/-! Genuine E2605 coefficient batch 5001..25000; shard 161.
Candidate integer values from independent UNTRUSTED CSV, but each
single actual LFunction coefficient equality independently kernel checked
via the certified one-dimensional Gaussian integer evaluator.
NO native_decide, no external proof assumptions. -/
namespace GPT6Coeff25000
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem coeff_24357 : GPT6FastE2605.fastE2605Coeff1D 24357 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24357 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24357 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24357 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24357 (by decide)]
  exact coeff_24357
#print axioms elliptic_coeff_24357

theorem coeff_24361 : GPT6FastE2605.fastE2605Coeff1D 24361 = (-148:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 17 1433
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 24361 =
    GPT6FastE2605.fastE2605Coeff1D 17 *
    GPT6FastE2605.fastE2605Coeff1D 1433 at h
  rw [h, GPT6Coeff1000.coeff_17, GPT6Coeff5000.coeff_1433]
  norm_num
theorem elliptic_coeff_24361 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24361 = (-148:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24361 (by decide)]
  exact coeff_24361
#print axioms elliptic_coeff_24361

theorem coeff_24369 : GPT6FastE2605.fastE2605Coeff1D 24369 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24369 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24369 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24369 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24369 (by decide)]
  exact coeff_24369
#print axioms elliptic_coeff_24369

theorem coeff_24373 : GPT6FastE2605.fastE2605Coeff1D 24373 = (146:ℤ) := by decide +kernel
theorem elliptic_coeff_24373 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24373 = (146:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24373 (by decide)]
  exact coeff_24373
#print axioms elliptic_coeff_24373

theorem coeff_24377 : GPT6FastE2605.fastE2605Coeff1D 24377 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24377 19
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24377 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24377 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24377 (by decide)]
  exact coeff_24377
#print axioms elliptic_coeff_24377

theorem coeff_24381 : GPT6FastE2605.fastE2605Coeff1D 24381 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24381 7
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24381 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24381 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24381 (by decide)]
  exact coeff_24381
#print axioms elliptic_coeff_24381

theorem coeff_24389 : GPT6FastE2605.fastE2605Coeff1D 24389 = (-420:ℤ) := by decide +kernel
theorem elliptic_coeff_24389 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24389 = (-420:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24389 (by decide)]
  exact coeff_24389
#print axioms elliptic_coeff_24389

theorem coeff_24393 : GPT6FastE2605.fastE2605Coeff1D 24393 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24393 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24393 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24393 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24393 (by decide)]
  exact coeff_24393
#print axioms elliptic_coeff_24393

theorem coeff_24397 : GPT6FastE2605.fastE2605Coeff1D 24397 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24397 31
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24397 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24397 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24397 (by decide)]
  exact coeff_24397
#print axioms elliptic_coeff_24397

theorem coeff_24401 : GPT6FastE2605.fastE2605Coeff1D 24401 = (492:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 13 1877
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 24401 =
    GPT6FastE2605.fastE2605Coeff1D 13 *
    GPT6FastE2605.fastE2605Coeff1D 1877 at h
  rw [h, GPT6Coeff1000.coeff_13, GPT6Coeff5000.coeff_1877]
  norm_num
theorem elliptic_coeff_24401 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24401 = (492:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24401 (by decide)]
  exact coeff_24401
#print axioms elliptic_coeff_24401

theorem coeff_24409 : GPT6FastE2605.fastE2605Coeff1D 24409 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24409 7
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24409 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24409 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24409 (by decide)]
  exact coeff_24409
#print axioms elliptic_coeff_24409

theorem coeff_24413 : GPT6FastE2605.fastE2605Coeff1D 24413 = (266:ℤ) := by decide +kernel
theorem elliptic_coeff_24413 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24413 = (266:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24413 (by decide)]
  exact coeff_24413
#print axioms elliptic_coeff_24413

theorem coeff_24417 : GPT6FastE2605.fastE2605Coeff1D 24417 = (18:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 9 2713
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 24417 =
    GPT6FastE2605.fastE2605Coeff1D 9 *
    GPT6FastE2605.fastE2605Coeff1D 2713 at h
  rw [h, GPT6Coeff1000.coeff_9, GPT6Coeff5000.coeff_2713]
  norm_num
theorem elliptic_coeff_24417 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24417 = (18:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24417 (by decide)]
  exact coeff_24417
#print axioms elliptic_coeff_24417

theorem coeff_24421 : GPT6FastE2605.fastE2605Coeff1D 24421 = (-222:ℤ) := by decide +kernel
theorem elliptic_coeff_24421 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24421 = (-222:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24421 (by decide)]
  exact coeff_24421
#print axioms elliptic_coeff_24421

theorem coeff_24429 : GPT6FastE2605.fastE2605Coeff1D 24429 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24429 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24429 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24429 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24429 (by decide)]
  exact coeff_24429
#print axioms elliptic_coeff_24429

theorem coeff_24433 : GPT6FastE2605.fastE2605Coeff1D 24433 = (532:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 53 461
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 24433 =
    GPT6FastE2605.fastE2605Coeff1D 53 *
    GPT6FastE2605.fastE2605Coeff1D 461 at h
  rw [h, GPT6Coeff1000.coeff_53, GPT6Coeff1000.coeff_461]
  norm_num
theorem elliptic_coeff_24433 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24433 = (532:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24433 (by decide)]
  exact coeff_24433
#print axioms elliptic_coeff_24433

theorem coeff_24437 : GPT6FastE2605.fastE2605Coeff1D 24437 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24437 7
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24437 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24437 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24437 (by decide)]
  exact coeff_24437
#print axioms elliptic_coeff_24437

theorem coeff_24441 : GPT6FastE2605.fastE2605Coeff1D 24441 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24441 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24441 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24441 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24441 (by decide)]
  exact coeff_24441
#print axioms elliptic_coeff_24441

theorem coeff_24449 : GPT6FastE2605.fastE2605Coeff1D 24449 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24449 23
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24449 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24449 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24449 (by decide)]
  exact coeff_24449
#print axioms elliptic_coeff_24449

theorem coeff_24453 : GPT6FastE2605.fastE2605Coeff1D 24453 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24453 11
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24453 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24453 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24453 (by decide)]
  exact coeff_24453
#print axioms elliptic_coeff_24453

theorem coeff_24457 : GPT6FastE2605.fastE2605Coeff1D 24457 = (100:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 37 661
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 24457 =
    GPT6FastE2605.fastE2605Coeff1D 37 *
    GPT6FastE2605.fastE2605Coeff1D 661 at h
  rw [h, GPT6Coeff1000.coeff_37, GPT6Coeff1000.coeff_661]
  norm_num
theorem elliptic_coeff_24457 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24457 = (100:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24457 (by decide)]
  exact coeff_24457
#print axioms elliptic_coeff_24457

theorem coeff_24461 : GPT6FastE2605.fastE2605Coeff1D 24461 = (-20:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 61 401
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 24461 =
    GPT6FastE2605.fastE2605Coeff1D 61 *
    GPT6FastE2605.fastE2605Coeff1D 401 at h
  rw [h, GPT6Coeff1000.coeff_61, GPT6Coeff1000.coeff_401]
  norm_num
theorem elliptic_coeff_24461 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24461 = (-20:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24461 (by decide)]
  exact coeff_24461
#print axioms elliptic_coeff_24461

theorem coeff_24469 : GPT6FastE2605.fastE2605Coeff1D 24469 = (174:ℤ) := by decide +kernel
theorem elliptic_coeff_24469 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24469 = (174:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24469 (by decide)]
  exact coeff_24469
#print axioms elliptic_coeff_24469

theorem coeff_24473 : GPT6FastE2605.fastE2605Coeff1D 24473 = (74:ℤ) := by decide +kernel
theorem elliptic_coeff_24473 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24473 = (74:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24473 (by decide)]
  exact coeff_24473
#print axioms elliptic_coeff_24473

end GPT6Coeff25000
