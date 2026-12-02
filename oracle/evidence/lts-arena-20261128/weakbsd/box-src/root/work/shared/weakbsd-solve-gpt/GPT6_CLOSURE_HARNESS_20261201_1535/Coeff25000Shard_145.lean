import E2605FastOneDimAllCoefficients
import CMInertZero
import E2605FastMul
import Coeff1000Shard_000
import Coeff1000Shard_001
import Coeff1000Shard_003
import Coeff5000Shard_003
import Coeff5000Shard_007
import Coeff5000Shard_015
/-! Genuine E2605 coefficient batch 5001..25000; shard 145.
Candidate integer values from independent UNTRUSTED CSV, but each
single actual LFunction coefficient equality independently kernel checked
via the certified one-dimensional Gaussian integer evaluator.
NO native_decide, no external proof assumptions. -/
namespace GPT6Coeff25000
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem coeff_22437 : GPT6FastE2605.fastE2605Coeff1D 22437 = (-162:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 81 277
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 22437 =
    GPT6FastE2605.fastE2605Coeff1D 81 *
    GPT6FastE2605.fastE2605Coeff1D 277 at h
  rw [h, GPT6Coeff1000.coeff_81, GPT6Coeff1000.coeff_277]
  norm_num
theorem elliptic_coeff_22437 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22437 = (-162:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22437 (by decide)]
  exact coeff_22437
#print axioms elliptic_coeff_22437

theorem coeff_22441 : GPT6FastE2605.fastE2605Coeff1D 22441 = (230:ℤ) := by decide +kernel
theorem elliptic_coeff_22441 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22441 = (230:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22441 (by decide)]
  exact coeff_22441
#print axioms elliptic_coeff_22441

theorem coeff_22449 : GPT6FastE2605.fastE2605Coeff1D 22449 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22449 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22449 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22449 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22449 (by decide)]
  exact coeff_22449
#print axioms elliptic_coeff_22449

theorem coeff_22453 : GPT6FastE2605.fastE2605Coeff1D 22453 = (-174:ℤ) := by decide +kernel
theorem elliptic_coeff_22453 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22453 = (-174:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22453 (by decide)]
  exact coeff_22453
#print axioms elliptic_coeff_22453

theorem coeff_22457 : GPT6FastE2605.fastE2605Coeff1D 22457 = (20:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 17 1321
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 22457 =
    GPT6FastE2605.fastE2605Coeff1D 17 *
    GPT6FastE2605.fastE2605Coeff1D 1321 at h
  rw [h, GPT6Coeff1000.coeff_17, GPT6Coeff5000.coeff_1321]
  norm_num
theorem elliptic_coeff_22457 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22457 = (20:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22457 (by decide)]
  exact coeff_22457
#print axioms elliptic_coeff_22457

theorem coeff_22461 : GPT6FastE2605.fastE2605Coeff1D 22461 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22461 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22461 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22461 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22461 (by decide)]
  exact coeff_22461
#print axioms elliptic_coeff_22461

theorem coeff_22469 : GPT6FastE2605.fastE2605Coeff1D 22469 = (290:ℤ) := by decide +kernel
theorem elliptic_coeff_22469 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22469 = (290:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22469 (by decide)]
  exact coeff_22469
#print axioms elliptic_coeff_22469

theorem coeff_22473 : GPT6FastE2605.fastE2605Coeff1D 22473 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22473 11
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22473 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22473 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22473 (by decide)]
  exact coeff_22473
#print axioms elliptic_coeff_22473

theorem coeff_22477 : GPT6FastE2605.fastE2605Coeff1D 22477 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22477 7
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22477 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22477 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22477 (by decide)]
  exact coeff_22477
#print axioms elliptic_coeff_22477

theorem coeff_22481 : GPT6FastE2605.fastE2605Coeff1D 22481 = (190:ℤ) := by decide +kernel
theorem elliptic_coeff_22481 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22481 = (190:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22481 (by decide)]
  exact coeff_22481
#print axioms elliptic_coeff_22481

theorem coeff_22489 : GPT6FastE2605.fastE2605Coeff1D 22489 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22489 43
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22489 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22489 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22489 (by decide)]
  exact coeff_22489
#print axioms elliptic_coeff_22489

theorem coeff_22493 : GPT6FastE2605.fastE2605Coeff1D 22493 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22493 83
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22493 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22493 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22493 (by decide)]
  exact coeff_22493
#print axioms elliptic_coeff_22493

theorem coeff_22497 : GPT6FastE2605.fastE2605Coeff1D 22497 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22497 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22497 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22497 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22497 (by decide)]
  exact coeff_22497
#print axioms elliptic_coeff_22497

theorem coeff_22501 : GPT6FastE2605.fastE2605Coeff1D 22501 = (-2:ℤ) := by decide +kernel
theorem elliptic_coeff_22501 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22501 = (-2:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22501 (by decide)]
  exact coeff_22501
#print axioms elliptic_coeff_22501

theorem coeff_22509 : GPT6FastE2605.fastE2605Coeff1D 22509 = (300:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 9 2501
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 22509 =
    GPT6FastE2605.fastE2605Coeff1D 9 *
    GPT6FastE2605.fastE2605Coeff1D 2501 at h
  rw [h, GPT6Coeff1000.coeff_9, GPT6Coeff5000.coeff_2501]
  norm_num
theorem elliptic_coeff_22509 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22509 = (300:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22509 (by decide)]
  exact coeff_22509
#print axioms elliptic_coeff_22509

theorem coeff_22513 : GPT6FastE2605.fastE2605Coeff1D 22513 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22513 47
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22513 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22513 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22513 (by decide)]
  exact coeff_22513
#print axioms elliptic_coeff_22513

theorem coeff_22517 : GPT6FastE2605.fastE2605Coeff1D 22517 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22517 11
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22517 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22517 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22517 (by decide)]
  exact coeff_22517
#print axioms elliptic_coeff_22517

theorem coeff_22521 : GPT6FastE2605.fastE2605Coeff1D 22521 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22521 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22521 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22521 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22521 (by decide)]
  exact coeff_22521
#print axioms elliptic_coeff_22521

theorem coeff_22529 : GPT6FastE2605.fastE2605Coeff1D 22529 = (204:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 13 1733
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 22529 =
    GPT6FastE2605.fastE2605Coeff1D 13 *
    GPT6FastE2605.fastE2605Coeff1D 1733 at h
  rw [h, GPT6Coeff1000.coeff_13, GPT6Coeff5000.coeff_1733]
  norm_num
theorem elliptic_coeff_22529 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22529 = (204:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22529 (by decide)]
  exact coeff_22529
#print axioms elliptic_coeff_22529

theorem coeff_22533 : GPT6FastE2605.fastE2605Coeff1D 22533 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22533 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22533 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22533 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22533 (by decide)]
  exact coeff_22533
#print axioms elliptic_coeff_22533

theorem coeff_22537 : GPT6FastE2605.fastE2605Coeff1D 22537 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22537 31
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22537 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22537 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22537 (by decide)]
  exact coeff_22537
#print axioms elliptic_coeff_22537

theorem coeff_22541 : GPT6FastE2605.fastE2605Coeff1D 22541 = (70:ℤ) := by decide +kernel
theorem elliptic_coeff_22541 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22541 = (70:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22541 (by decide)]
  exact coeff_22541
#print axioms elliptic_coeff_22541

theorem coeff_22549 : GPT6FastE2605.fastE2605Coeff1D 22549 = (-14:ℤ) := by decide +kernel
theorem elliptic_coeff_22549 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22549 = (-14:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22549 (by decide)]
  exact coeff_22549
#print axioms elliptic_coeff_22549

theorem coeff_22553 : GPT6FastE2605.fastE2605Coeff1D 22553 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22553 19
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22553 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22553 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22553 (by decide)]
  exact coeff_22553
#print axioms elliptic_coeff_22553

end GPT6Coeff25000
