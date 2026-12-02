import E2605FastOneDimAllCoefficients
import CMInertZero
import E2605FastMul
import E2605FastMul
import Coeff1000Shard_000
import Coeff1000Shard_005
import Coeff1000Shard_006
import Coeff5000Shard_002
import Coeff5000Shard_006
import Coeff5000Shard_014
/-! Genuine E2605 coefficient batch 5001..25000; shard 138.
Candidate integer values from independent UNTRUSTED CSV, but each
single actual LFunction coefficient equality independently kernel checked
via the certified one-dimensional Gaussian integer evaluator.
NO native_decide, no external proof assumptions. -/
namespace GPT6Coeff25000
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem coeff_21597 : GPT6FastE2605.fastE2605Coeff1D 21597 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 21597 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_21597 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21597 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21597 (by decide)]
  exact coeff_21597
#print axioms elliptic_coeff_21597

theorem coeff_21601 : GPT6FastE2605.fastE2605Coeff1D 21601 = (-290:ℤ) := by decide +kernel
theorem elliptic_coeff_21601 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21601 = (-290:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21601 (by decide)]
  exact coeff_21601
#print axioms elliptic_coeff_21601

theorem coeff_21609 : GPT6FastE2605.fastE2605Coeff1D 21609 = (-147:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 9 2401
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 21609 =
    GPT6FastE2605.fastE2605Coeff1D 9 *
    GPT6FastE2605.fastE2605Coeff1D 2401 at h
  rw [h, GPT6Coeff1000.coeff_9, GPT6Coeff5000.coeff_2401]
  norm_num
theorem elliptic_coeff_21609 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21609 = (-147:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21609 (by decide)]
  exact coeff_21609
#print axioms elliptic_coeff_21609

theorem coeff_21613 : GPT6FastE2605.fastE2605Coeff1D 21613 = (294:ℤ) := by decide +kernel
theorem elliptic_coeff_21613 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21613 = (294:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21613 (by decide)]
  exact coeff_21613
#print axioms elliptic_coeff_21613

theorem coeff_21617 : GPT6FastE2605.fastE2605Coeff1D 21617 = (158:ℤ) := by decide +kernel
theorem elliptic_coeff_21617 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21617 = (158:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21617 (by decide)]
  exact coeff_21617
#print axioms elliptic_coeff_21617

theorem coeff_21621 : GPT6FastE2605.fastE2605Coeff1D 21621 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 21621 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_21621 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21621 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21621 (by decide)]
  exact coeff_21621
#print axioms elliptic_coeff_21621

theorem coeff_21629 : GPT6FastE2605.fastE2605Coeff1D 21629 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 21629 43
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_21629 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21629 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21629 (by decide)]
  exact coeff_21629
#print axioms elliptic_coeff_21629

theorem coeff_21633 : GPT6FastE2605.fastE2605Coeff1D 21633 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 21633 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_21633 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21633 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21633 (by decide)]
  exact coeff_21633
#print axioms elliptic_coeff_21633

theorem coeff_21637 : GPT6FastE2605.fastE2605Coeff1D 21637 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 21637 7
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_21637 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21637 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21637 (by decide)]
  exact coeff_21637
#print axioms elliptic_coeff_21637

theorem coeff_21641 : GPT6FastE2605.fastE2605Coeff1D 21641 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 21641 19
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_21641 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21641 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21641 (by decide)]
  exact coeff_21641
#print axioms elliptic_coeff_21641

theorem coeff_21649 : GPT6FastE2605.fastE2605Coeff1D 21649 = (130:ℤ) := by decide +kernel
theorem elliptic_coeff_21649 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21649 = (130:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21649 (by decide)]
  exact coeff_21649
#print axioms elliptic_coeff_21649

theorem coeff_21653 : GPT6FastE2605.fastE2605Coeff1D 21653 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 21653 59
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_21653 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21653 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21653 (by decide)]
  exact coeff_21653
#print axioms elliptic_coeff_21653

theorem coeff_21657 : GPT6FastE2605.fastE2605Coeff1D 21657 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 21657 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_21657 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21657 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21657 (by decide)]
  exact coeff_21657
#print axioms elliptic_coeff_21657

theorem coeff_21661 : GPT6FastE2605.fastE2605Coeff1D 21661 = (138:ℤ) := by decide +kernel
theorem elliptic_coeff_21661 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21661 = (138:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21661 (by decide)]
  exact coeff_21661
#print axioms elliptic_coeff_21661

theorem coeff_21669 : GPT6FastE2605.fastE2605Coeff1D 21669 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 21669 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_21669 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21669 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21669 (by decide)]
  exact coeff_21669
#print axioms elliptic_coeff_21669

theorem coeff_21673 : GPT6FastE2605.fastE2605Coeff1D 21673 = (-294:ℤ) := by decide +kernel
theorem elliptic_coeff_21673 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21673 = (-294:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21673 (by decide)]
  exact coeff_21673
#print axioms elliptic_coeff_21673

theorem coeff_21677 : GPT6FastE2605.fastE2605Coeff1D 21677 = (-84:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 53 409
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 21677 =
    GPT6FastE2605.fastE2605Coeff1D 53 *
    GPT6FastE2605.fastE2605Coeff1D 409 at h
  rw [h, GPT6Coeff1000.coeff_53, GPT6Coeff1000.coeff_409]
  norm_num
theorem elliptic_coeff_21677 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21677 = (-84:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21677 (by decide)]
  exact coeff_21677
#print axioms elliptic_coeff_21677

theorem coeff_21681 : GPT6FastE2605.fastE2605Coeff1D 21681 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 21681 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_21681 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21681 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21681 (by decide)]
  exact coeff_21681
#print axioms elliptic_coeff_21681

theorem coeff_21689 : GPT6FastE2605.fastE2605Coeff1D 21689 = (230:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 41 529
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 21689 =
    GPT6FastE2605.fastE2605Coeff1D 41 *
    GPT6FastE2605.fastE2605Coeff1D 529 at h
  rw [h, GPT6Coeff1000.coeff_41, GPT6Coeff1000.coeff_529]
  norm_num
theorem elliptic_coeff_21689 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21689 = (230:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21689 (by decide)]
  exact coeff_21689
#print axioms elliptic_coeff_21689

theorem coeff_21693 : GPT6FastE2605.fastE2605Coeff1D 21693 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 21693 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_21693 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21693 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21693 (by decide)]
  exact coeff_21693
#print axioms elliptic_coeff_21693

theorem coeff_21697 : GPT6FastE2605.fastE2605Coeff1D 21697 = (-180:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 13 1669
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 21697 =
    GPT6FastE2605.fastE2605Coeff1D 13 *
    GPT6FastE2605.fastE2605Coeff1D 1669 at h
  rw [h, GPT6Coeff1000.coeff_13, GPT6Coeff5000.coeff_1669]
  norm_num
theorem elliptic_coeff_21697 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21697 = (-180:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21697 (by decide)]
  exact coeff_21697
#print axioms elliptic_coeff_21697

theorem coeff_21701 : GPT6FastE2605.fastE2605Coeff1D 21701 = (290:ℤ) := by decide +kernel
theorem elliptic_coeff_21701 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21701 = (290:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21701 (by decide)]
  exact coeff_21701
#print axioms elliptic_coeff_21701

theorem coeff_21709 : GPT6FastE2605.fastE2605Coeff1D 21709 = (-44:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 17 1277
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 21709 =
    GPT6FastE2605.fastE2605Coeff1D 17 *
    GPT6FastE2605.fastE2605Coeff1D 1277 at h
  rw [h, GPT6Coeff1000.coeff_17, GPT6Coeff5000.coeff_1277]
  norm_num
theorem elliptic_coeff_21709 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21709 = (-44:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21709 (by decide)]
  exact coeff_21709
#print axioms elliptic_coeff_21709

theorem coeff_21713 : GPT6FastE2605.fastE2605Coeff1D 21713 = (-146:ℤ) := by decide +kernel
theorem elliptic_coeff_21713 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21713 = (-146:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21713 (by decide)]
  exact coeff_21713
#print axioms elliptic_coeff_21713

end GPT6Coeff25000
