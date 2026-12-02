import E2605FastOneDimAllCoefficients
import CMInertZero
import E2605FastMul
import Coeff1000Shard_000
import Coeff1000Shard_001
import Coeff1000Shard_002
import Coeff5000Shard_008
import Coeff5000Shard_016
/-! Genuine E2605 coefficient batch 5001..25000; shard 154.
Candidate integer values from independent UNTRUSTED CSV, but each
single actual LFunction coefficient equality independently kernel checked
via the certified one-dimensional Gaussian integer evaluator.
NO native_decide, no external proof assumptions. -/
namespace GPT6Coeff25000
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem coeff_23517 : GPT6FastE2605.fastE2605Coeff1D 23517 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23517 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23517 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23517 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23517 (by decide)]
  exact coeff_23517
#print axioms elliptic_coeff_23517

theorem coeff_23521 : GPT6FastE2605.fastE2605Coeff1D 23521 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23521 43
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23521 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23521 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23521 (by decide)]
  exact coeff_23521
#print axioms elliptic_coeff_23521

theorem coeff_23529 : GPT6FastE2605.fastE2605Coeff1D 23529 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23529 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23529 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23529 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23529 (by decide)]
  exact coeff_23529
#print axioms elliptic_coeff_23529

theorem coeff_23533 : GPT6FastE2605.fastE2605Coeff1D 23533 = (52:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 101 233
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 23533 =
    GPT6FastE2605.fastE2605Coeff1D 101 *
    GPT6FastE2605.fastE2605Coeff1D 233 at h
  rw [h, GPT6Coeff1000.coeff_101, GPT6Coeff1000.coeff_233]
  norm_num
theorem elliptic_coeff_23533 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23533 = (52:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23533 (by decide)]
  exact coeff_23533
#print axioms elliptic_coeff_23533

theorem coeff_23537 : GPT6FastE2605.fastE2605Coeff1D 23537 = (-142:ℤ) := by decide +kernel
theorem elliptic_coeff_23537 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23537 = (-142:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23537 (by decide)]
  exact coeff_23537
#print axioms elliptic_coeff_23537

theorem coeff_23541 : GPT6FastE2605.fastE2605Coeff1D 23541 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23541 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23541 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23541 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23541 (by decide)]
  exact coeff_23541
#print axioms elliptic_coeff_23541

theorem coeff_23549 : GPT6FastE2605.fastE2605Coeff1D 23549 = (214:ℤ) := by decide +kernel
theorem elliptic_coeff_23549 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23549 = (214:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23549 (by decide)]
  exact coeff_23549
#print axioms elliptic_coeff_23549

theorem coeff_23553 : GPT6FastE2605.fastE2605Coeff1D 23553 = (306:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 9 2617
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 23553 =
    GPT6FastE2605.fastE2605Coeff1D 9 *
    GPT6FastE2605.fastE2605Coeff1D 2617 at h
  rw [h, GPT6Coeff1000.coeff_9, GPT6Coeff5000.coeff_2617]
  norm_num
theorem elliptic_coeff_23553 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23553 = (306:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23553 (by decide)]
  exact coeff_23553
#print axioms elliptic_coeff_23553

theorem coeff_23557 : GPT6FastE2605.fastE2605Coeff1D 23557 = (222:ℤ) := by decide +kernel
theorem elliptic_coeff_23557 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23557 = (222:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23557 (by decide)]
  exact coeff_23557
#print axioms elliptic_coeff_23557

theorem coeff_23561 : GPT6FastE2605.fastE2605Coeff1D 23561 = (-262:ℤ) := by decide +kernel
theorem elliptic_coeff_23561 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23561 = (-262:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23561 (by decide)]
  exact coeff_23561
#print axioms elliptic_coeff_23561

theorem coeff_23569 : GPT6FastE2605.fastE2605Coeff1D 23569 = (84:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 13 1813
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 23569 =
    GPT6FastE2605.fastE2605Coeff1D 13 *
    GPT6FastE2605.fastE2605Coeff1D 1813 at h
  rw [h, GPT6Coeff1000.coeff_13, GPT6Coeff5000.coeff_1813]
  norm_num
theorem elliptic_coeff_23569 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23569 = (84:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23569 (by decide)]
  exact coeff_23569
#print axioms elliptic_coeff_23569

theorem coeff_23573 : GPT6FastE2605.fastE2605Coeff1D 23573 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23573 11
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23573 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23573 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23573 (by decide)]
  exact coeff_23573
#print axioms elliptic_coeff_23573

theorem coeff_23577 : GPT6FastE2605.fastE2605Coeff1D 23577 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23577 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23577 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23577 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23577 (by decide)]
  exact coeff_23577
#print axioms elliptic_coeff_23577

theorem coeff_23581 : GPT6FastE2605.fastE2605Coeff1D 23581 = (-150:ℤ) := by decide +kernel
theorem elliptic_coeff_23581 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23581 = (-150:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23581 (by decide)]
  exact coeff_23581
#print axioms elliptic_coeff_23581

theorem coeff_23589 : GPT6FastE2605.fastE2605Coeff1D 23589 = (-66:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 9 2621
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 23589 =
    GPT6FastE2605.fastE2605Coeff1D 9 *
    GPT6FastE2605.fastE2605Coeff1D 2621 at h
  rw [h, GPT6Coeff1000.coeff_9, GPT6Coeff5000.coeff_2621]
  norm_num
theorem elliptic_coeff_23589 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23589 = (-66:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23589 (by decide)]
  exact coeff_23589
#print axioms elliptic_coeff_23589

theorem coeff_23593 : GPT6FastE2605.fastE2605Coeff1D 23593 = (246:ℤ) := by decide +kernel
theorem elliptic_coeff_23593 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23593 = (246:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23593 (by decide)]
  exact coeff_23593
#print axioms elliptic_coeff_23593

theorem coeff_23597 : GPT6FastE2605.fastE2605Coeff1D 23597 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23597 7
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23597 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23597 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23597 (by decide)]
  exact coeff_23597
#print axioms elliptic_coeff_23597

theorem coeff_23601 : GPT6FastE2605.fastE2605Coeff1D 23601 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23601 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23601 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23601 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23601 (by decide)]
  exact coeff_23601
#print axioms elliptic_coeff_23601

theorem coeff_23609 : GPT6FastE2605.fastE2605Coeff1D 23609 = (-170:ℤ) := by decide +kernel
theorem elliptic_coeff_23609 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23609 = (-170:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23609 (by decide)]
  exact coeff_23609
#print axioms elliptic_coeff_23609

theorem coeff_23613 : GPT6FastE2605.fastE2605Coeff1D 23613 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23613 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23613 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23613 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23613 (by decide)]
  exact coeff_23613
#print axioms elliptic_coeff_23613

theorem coeff_23617 : GPT6FastE2605.fastE2605Coeff1D 23617 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23617 11
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23617 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23617 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23617 (by decide)]
  exact coeff_23617
#print axioms elliptic_coeff_23617

theorem coeff_23621 : GPT6FastE2605.fastE2605Coeff1D 23621 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23621 23
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23621 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23621 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23621 (by decide)]
  exact coeff_23621
#print axioms elliptic_coeff_23621

theorem coeff_23629 : GPT6FastE2605.fastE2605Coeff1D 23629 = (-230:ℤ) := by decide +kernel
theorem elliptic_coeff_23629 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23629 = (-230:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23629 (by decide)]
  exact coeff_23629
#print axioms elliptic_coeff_23629

theorem coeff_23633 : GPT6FastE2605.fastE2605Coeff1D 23633 = (46:ℤ) := by decide +kernel
theorem elliptic_coeff_23633 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23633 = (46:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23633 (by decide)]
  exact coeff_23633
#print axioms elliptic_coeff_23633

end GPT6Coeff25000
