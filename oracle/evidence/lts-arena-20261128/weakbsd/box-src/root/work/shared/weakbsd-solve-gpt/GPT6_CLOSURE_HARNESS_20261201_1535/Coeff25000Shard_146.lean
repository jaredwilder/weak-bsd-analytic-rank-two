import E2605FastOneDimAllCoefficients
import CMInertZero
import E2605FastMul
import Coeff1000Shard_000
import Coeff1000Shard_001
import Coeff1000Shard_002
import Coeff1000Shard_005
import Coeff5000Shard_007
import Coeff5000Shard_015
/-! Genuine E2605 coefficient batch 5001..25000; shard 146.
Candidate integer values from independent UNTRUSTED CSV, but each
single actual LFunction coefficient equality independently kernel checked
via the certified one-dimensional Gaussian integer evaluator.
NO native_decide, no external proof assumptions. -/
namespace GPT6Coeff25000
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem coeff_22557 : GPT6FastE2605.fastE2605Coeff1D 22557 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22557 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22557 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22557 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22557 (by decide)]
  exact coeff_22557
#print axioms elliptic_coeff_22557

theorem coeff_22561 : GPT6FastE2605.fastE2605Coeff1D 22561 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22561 7
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22561 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22561 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22561 (by decide)]
  exact coeff_22561
#print axioms elliptic_coeff_22561

theorem coeff_22569 : GPT6FastE2605.fastE2605Coeff1D 22569 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22569 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22569 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22569 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22569 (by decide)]
  exact coeff_22569
#print axioms elliptic_coeff_22569

theorem coeff_22573 : GPT6FastE2605.fastE2605Coeff1D 22573 = (-186:ℤ) := by decide +kernel
theorem elliptic_coeff_22573 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22573 = (-186:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22573 (by decide)]
  exact coeff_22573
#print axioms elliptic_coeff_22573

theorem coeff_22577 : GPT6FastE2605.fastE2605Coeff1D 22577 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22577 107
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22577 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22577 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22577 (by decide)]
  exact coeff_22577
#print axioms elliptic_coeff_22577

theorem coeff_22581 : GPT6FastE2605.fastE2605Coeff1D 22581 = (-252:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 9 2509
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 22581 =
    GPT6FastE2605.fastE2605Coeff1D 9 *
    GPT6FastE2605.fastE2605Coeff1D 2509 at h
  rw [h, GPT6Coeff1000.coeff_9, GPT6Coeff5000.coeff_2509]
  norm_num
theorem elliptic_coeff_22581 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22581 = (-252:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22581 (by decide)]
  exact coeff_22581
#print axioms elliptic_coeff_22581

theorem coeff_22589 : GPT6FastE2605.fastE2605Coeff1D 22589 = (266:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 49 461
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 22589 =
    GPT6FastE2605.fastE2605Coeff1D 49 *
    GPT6FastE2605.fastE2605Coeff1D 461 at h
  rw [h, GPT6Coeff1000.coeff_49, GPT6Coeff1000.coeff_461]
  norm_num
theorem elliptic_coeff_22589 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22589 = (266:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22589 (by decide)]
  exact coeff_22589
#print axioms elliptic_coeff_22589

theorem coeff_22593 : GPT6FastE2605.fastE2605Coeff1D 22593 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22593 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22593 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22593 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22593 (by decide)]
  exact coeff_22593
#print axioms elliptic_coeff_22593

theorem coeff_22597 : GPT6FastE2605.fastE2605Coeff1D 22597 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22597 59
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22597 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22597 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22597 (by decide)]
  exact coeff_22597
#print axioms elliptic_coeff_22597

theorem coeff_22601 : GPT6FastE2605.fastE2605Coeff1D 22601 = (468:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 97 233
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 22601 =
    GPT6FastE2605.fastE2605Coeff1D 97 *
    GPT6FastE2605.fastE2605Coeff1D 233 at h
  rw [h, GPT6Coeff1000.coeff_97, GPT6Coeff1000.coeff_233]
  norm_num
theorem elliptic_coeff_22601 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22601 = (468:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22601 (by decide)]
  exact coeff_22601
#print axioms elliptic_coeff_22601

theorem coeff_22609 : GPT6FastE2605.fastE2605Coeff1D 22609 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22609 23
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22609 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22609 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22609 (by decide)]
  exact coeff_22609
#print axioms elliptic_coeff_22609

theorem coeff_22613 : GPT6FastE2605.fastE2605Coeff1D 22613 = (274:ℤ) := by decide +kernel
theorem elliptic_coeff_22613 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22613 = (274:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22613 (by decide)]
  exact coeff_22613
#print axioms elliptic_coeff_22613

theorem coeff_22617 : GPT6FastE2605.fastE2605Coeff1D 22617 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22617 7
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22617 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22617 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22617 (by decide)]
  exact coeff_22617
#print axioms elliptic_coeff_22617

theorem coeff_22621 : GPT6FastE2605.fastE2605Coeff1D 22621 = (-22:ℤ) := by decide +kernel
theorem elliptic_coeff_22621 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22621 = (-22:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22621 (by decide)]
  exact coeff_22621
#print axioms elliptic_coeff_22621

theorem coeff_22629 : GPT6FastE2605.fastE2605Coeff1D 22629 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22629 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22629 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22629 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22629 (by decide)]
  exact coeff_22629
#print axioms elliptic_coeff_22629

theorem coeff_22633 : GPT6FastE2605.fastE2605Coeff1D 22633 = (-348:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 13 1741
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 22633 =
    GPT6FastE2605.fastE2605Coeff1D 13 *
    GPT6FastE2605.fastE2605Coeff1D 1741 at h
  rw [h, GPT6Coeff1000.coeff_13, GPT6Coeff5000.coeff_1741]
  norm_num
theorem elliptic_coeff_22633 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22633 = (-348:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22633 (by decide)]
  exact coeff_22633
#print axioms elliptic_coeff_22633

theorem coeff_22637 : GPT6FastE2605.fastE2605Coeff1D 22637 = (-262:ℤ) := by decide +kernel
theorem elliptic_coeff_22637 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22637 = (-262:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22637 (by decide)]
  exact coeff_22637
#print axioms elliptic_coeff_22637

theorem coeff_22641 : GPT6FastE2605.fastE2605Coeff1D 22641 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22641 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22641 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22641 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22641 (by decide)]
  exact coeff_22641
#print axioms elliptic_coeff_22641

theorem coeff_22649 : GPT6FastE2605.fastE2605Coeff1D 22649 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22649 11
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22649 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22649 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22649 (by decide)]
  exact coeff_22649
#print axioms elliptic_coeff_22649

theorem coeff_22653 : GPT6FastE2605.fastE2605Coeff1D 22653 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22653 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22653 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22653 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22653 (by decide)]
  exact coeff_22653
#print axioms elliptic_coeff_22653

theorem coeff_22657 : GPT6FastE2605.fastE2605Coeff1D 22657 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22657 139
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22657 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22657 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22657 (by decide)]
  exact coeff_22657
#print axioms elliptic_coeff_22657

theorem coeff_22661 : GPT6FastE2605.fastE2605Coeff1D 22661 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22661 31
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22661 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22661 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22661 (by decide)]
  exact coeff_22661
#print axioms elliptic_coeff_22661

theorem coeff_22669 : GPT6FastE2605.fastE2605Coeff1D 22669 = (-26:ℤ) := by decide +kernel
theorem elliptic_coeff_22669 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22669 = (-26:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22669 (by decide)]
  exact coeff_22669
#print axioms elliptic_coeff_22669

theorem coeff_22673 : GPT6FastE2605.fastE2605Coeff1D 22673 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22673 7
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22673 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22673 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22673 (by decide)]
  exact coeff_22673
#print axioms elliptic_coeff_22673

end GPT6Coeff25000
