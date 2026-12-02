import E2605FastOneDimAllCoefficients
import CMInertZero
import E2605FastMul
import Coeff1000Shard_000
import Coeff1000Shard_001
import Coeff1000Shard_003
import Coeff1000Shard_010
import Coeff5000Shard_003
import Coeff5000Shard_008
import Coeff5000Shard_016
/-! Genuine E2605 coefficient batch 5001..25000; shard 153.
Candidate integer values from independent UNTRUSTED CSV, but each
single actual LFunction coefficient equality independently kernel checked
via the certified one-dimensional Gaussian integer evaluator.
NO native_decide, no external proof assumptions. -/
namespace GPT6Coeff25000
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem coeff_23397 : GPT6FastE2605.fastE2605Coeff1D 23397 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23397 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23397 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23397 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23397 (by decide)]
  exact coeff_23397
#print axioms elliptic_coeff_23397

theorem coeff_23401 : GPT6FastE2605.fastE2605Coeff1D 23401 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23401 7
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23401 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23401 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23401 (by decide)]
  exact coeff_23401
#print axioms elliptic_coeff_23401

theorem coeff_23409 : GPT6FastE2605.fastE2605Coeff1D 23409 = (-117:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 81 289
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 23409 =
    GPT6FastE2605.fastE2605Coeff1D 81 *
    GPT6FastE2605.fastE2605Coeff1D 289 at h
  rw [h, GPT6Coeff1000.coeff_81, GPT6Coeff1000.coeff_289]
  norm_num
theorem elliptic_coeff_23409 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23409 = (-117:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23409 (by decide)]
  exact coeff_23409
#print axioms elliptic_coeff_23409

theorem coeff_23413 : GPT6FastE2605.fastE2605Coeff1D 23413 = (420:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 13 1801
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 23413 =
    GPT6FastE2605.fastE2605Coeff1D 13 *
    GPT6FastE2605.fastE2605Coeff1D 1801 at h
  rw [h, GPT6Coeff1000.coeff_13, GPT6Coeff5000.coeff_1801]
  norm_num
theorem elliptic_coeff_23413 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23413 = (420:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23413 (by decide)]
  exact coeff_23413
#print axioms elliptic_coeff_23413

theorem coeff_23417 : GPT6FastE2605.fastE2605Coeff1D 23417 = (-278:ℤ) := by decide +kernel
theorem elliptic_coeff_23417 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23417 = (-278:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23417 (by decide)]
  exact coeff_23417
#print axioms elliptic_coeff_23417

theorem coeff_23421 : GPT6FastE2605.fastE2605Coeff1D 23421 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23421 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23421 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23421 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23421 (by decide)]
  exact coeff_23421
#print axioms elliptic_coeff_23421

theorem coeff_23429 : GPT6FastE2605.fastE2605Coeff1D 23429 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23429 7
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23429 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23429 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23429 (by decide)]
  exact coeff_23429
#print axioms elliptic_coeff_23429

theorem coeff_23433 : GPT6FastE2605.fastE2605Coeff1D 23433 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23433 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23433 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23433 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23433 (by decide)]
  exact coeff_23433
#print axioms elliptic_coeff_23433

theorem coeff_23437 : GPT6FastE2605.fastE2605Coeff1D 23437 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23437 23
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23437 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23437 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23437 (by decide)]
  exact coeff_23437
#print axioms elliptic_coeff_23437

theorem coeff_23441 : GPT6FastE2605.fastE2605Coeff1D 23441 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23441 11
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23441 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23441 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23441 (by decide)]
  exact coeff_23441
#print axioms elliptic_coeff_23441

theorem coeff_23449 : GPT6FastE2605.fastE2605Coeff1D 23449 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23449 131
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23449 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23449 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23449 (by decide)]
  exact coeff_23449
#print axioms elliptic_coeff_23449

theorem coeff_23453 : GPT6FastE2605.fastE2605Coeff1D 23453 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23453 47
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23453 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23453 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23453 (by decide)]
  exact coeff_23453
#print axioms elliptic_coeff_23453

theorem coeff_23457 : GPT6FastE2605.fastE2605Coeff1D 23457 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23457 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23457 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23457 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23457 (by decide)]
  exact coeff_23457
#print axioms elliptic_coeff_23457

theorem coeff_23461 : GPT6FastE2605.fastE2605Coeff1D 23461 = (-100:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 29 809
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 23461 =
    GPT6FastE2605.fastE2605Coeff1D 29 *
    GPT6FastE2605.fastE2605Coeff1D 809 at h
  rw [h, GPT6Coeff1000.coeff_29, GPT6Coeff1000.coeff_809]
  norm_num
theorem elliptic_coeff_23461 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23461 = (-100:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23461 (by decide)]
  exact coeff_23461
#print axioms elliptic_coeff_23461

theorem coeff_23469 : GPT6FastE2605.fastE2605Coeff1D 23469 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23469 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23469 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23469 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23469 (by decide)]
  exact coeff_23469
#print axioms elliptic_coeff_23469

theorem coeff_23473 : GPT6FastE2605.fastE2605Coeff1D 23473 = (306:ℤ) := by decide +kernel
theorem elliptic_coeff_23473 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23473 = (306:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23473 (by decide)]
  exact coeff_23473
#print axioms elliptic_coeff_23473

theorem coeff_23477 : GPT6FastE2605.fastE2605Coeff1D 23477 = (-60:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 17 1381
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 23477 =
    GPT6FastE2605.fastE2605Coeff1D 17 *
    GPT6FastE2605.fastE2605Coeff1D 1381 at h
  rw [h, GPT6Coeff1000.coeff_17, GPT6Coeff5000.coeff_1381]
  norm_num
theorem elliptic_coeff_23477 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23477 = (-60:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23477 (by decide)]
  exact coeff_23477
#print axioms elliptic_coeff_23477

theorem coeff_23481 : GPT6FastE2605.fastE2605Coeff1D 23481 = (282:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 9 2609
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 23481 =
    GPT6FastE2605.fastE2605Coeff1D 9 *
    GPT6FastE2605.fastE2605Coeff1D 2609 at h
  rw [h, GPT6Coeff1000.coeff_9, GPT6Coeff5000.coeff_2609]
  norm_num
theorem elliptic_coeff_23481 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23481 = (282:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23481 (by decide)]
  exact coeff_23481
#print axioms elliptic_coeff_23481

theorem coeff_23489 : GPT6FastE2605.fastE2605Coeff1D 23489 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23489 83
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23489 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23489 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23489 (by decide)]
  exact coeff_23489
#print axioms elliptic_coeff_23489

theorem coeff_23493 : GPT6FastE2605.fastE2605Coeff1D 23493 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23493 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23493 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23493 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23493 (by decide)]
  exact coeff_23493
#print axioms elliptic_coeff_23493

theorem coeff_23497 : GPT6FastE2605.fastE2605Coeff1D 23497 = (-298:ℤ) := by decide +kernel
theorem elliptic_coeff_23497 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23497 = (-298:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23497 (by decide)]
  exact coeff_23497
#print axioms elliptic_coeff_23497

theorem coeff_23501 : GPT6FastE2605.fastE2605Coeff1D 23501 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23501 71
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23501 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23501 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23501 (by decide)]
  exact coeff_23501
#print axioms elliptic_coeff_23501

theorem coeff_23509 : GPT6FastE2605.fastE2605Coeff1D 23509 = (-306:ℤ) := by decide +kernel
theorem elliptic_coeff_23509 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23509 = (-306:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23509 (by decide)]
  exact coeff_23509
#print axioms elliptic_coeff_23509

theorem coeff_23513 : GPT6FastE2605.fastE2605Coeff1D 23513 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23513 7
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23513 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23513 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23513 (by decide)]
  exact coeff_23513
#print axioms elliptic_coeff_23513

end GPT6Coeff25000
