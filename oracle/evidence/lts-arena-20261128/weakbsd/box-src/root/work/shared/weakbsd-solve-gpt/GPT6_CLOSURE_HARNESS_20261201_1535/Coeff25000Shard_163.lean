import E2605FastOneDimAllCoefficients
import CMInertZero
import E2605FastMul
import Coeff1000Shard_000
import Coeff1000Shard_001
import Coeff1000Shard_003
import Coeff1000Shard_004
import Coeff1000Shard_007
import Coeff5000Shard_004
import Coeff5000Shard_009
import Coeff5000Shard_017
/-! Genuine E2605 coefficient batch 5001..25000; shard 163.
Candidate integer values from independent UNTRUSTED CSV, but each
single actual LFunction coefficient equality independently kernel checked
via the certified one-dimensional Gaussian integer evaluator.
NO native_decide, no external proof assumptions. -/
namespace GPT6Coeff25000
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem coeff_24597 : GPT6FastE2605.fastE2605Coeff1D 24597 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24597 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24597 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24597 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24597 (by decide)]
  exact coeff_24597
#print axioms elliptic_coeff_24597

theorem coeff_24601 : GPT6FastE2605.fastE2605Coeff1D 24601 = (-108:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 73 337
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 24601 =
    GPT6FastE2605.fastE2605Coeff1D 73 *
    GPT6FastE2605.fastE2605Coeff1D 337 at h
  rw [h, GPT6Coeff1000.coeff_73, GPT6Coeff1000.coeff_337]
  norm_num
theorem elliptic_coeff_24601 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24601 = (-108:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24601 (by decide)]
  exact coeff_24601
#print axioms elliptic_coeff_24601

theorem coeff_24609 : GPT6FastE2605.fastE2605Coeff1D 24609 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24609 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24609 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24609 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24609 (by decide)]
  exact coeff_24609
#print axioms elliptic_coeff_24609

theorem coeff_24613 : GPT6FastE2605.fastE2605Coeff1D 24613 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24613 151
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24613 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24613 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24613 (by decide)]
  exact coeff_24613
#print axioms elliptic_coeff_24613

theorem coeff_24617 : GPT6FastE2605.fastE2605Coeff1D 24617 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24617 103
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24617 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24617 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24617 (by decide)]
  exact coeff_24617
#print axioms elliptic_coeff_24617

theorem coeff_24621 : GPT6FastE2605.fastE2605Coeff1D 24621 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24621 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24621 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24621 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24621 (by decide)]
  exact coeff_24621
#print axioms elliptic_coeff_24621

theorem coeff_24629 : GPT6FastE2605.fastE2605Coeff1D 24629 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24629 11
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24629 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24629 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24629 (by decide)]
  exact coeff_24629
#print axioms elliptic_coeff_24629

theorem coeff_24633 : GPT6FastE2605.fastE2605Coeff1D 24633 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24633 7
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24633 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24633 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24633 (by decide)]
  exact coeff_24633
#print axioms elliptic_coeff_24633

theorem coeff_24637 : GPT6FastE2605.fastE2605Coeff1D 24637 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24637 71
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24637 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24637 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24637 (by decide)]
  exact coeff_24637
#print axioms elliptic_coeff_24637

theorem coeff_24641 : GPT6FastE2605.fastE2605Coeff1D 24641 = (-100:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 41 601
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 24641 =
    GPT6FastE2605.fastE2605Coeff1D 41 *
    GPT6FastE2605.fastE2605Coeff1D 601 at h
  rw [h, GPT6Coeff1000.coeff_41, GPT6Coeff1000.coeff_601]
  norm_num
theorem elliptic_coeff_24641 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24641 = (-100:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24641 (by decide)]
  exact coeff_24641
#print axioms elliptic_coeff_24641

theorem coeff_24649 : GPT6FastE2605.fastE2605Coeff1D 24649 = (327:ℤ) := by decide +kernel
theorem elliptic_coeff_24649 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24649 = (327:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24649 (by decide)]
  exact coeff_24649
#print axioms elliptic_coeff_24649

theorem coeff_24653 : GPT6FastE2605.fastE2605Coeff1D 24653 = (180:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 89 277
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 24653 =
    GPT6FastE2605.fastE2605Coeff1D 89 *
    GPT6FastE2605.fastE2605Coeff1D 277 at h
  rw [h, GPT6Coeff1000.coeff_89, GPT6Coeff1000.coeff_277]
  norm_num
theorem elliptic_coeff_24653 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24653 = (180:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24653 (by decide)]
  exact coeff_24653
#print axioms elliptic_coeff_24653

theorem coeff_24657 : GPT6FastE2605.fastE2605Coeff1D 24657 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24657 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24657 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24657 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24657 (by decide)]
  exact coeff_24657
#print axioms elliptic_coeff_24657

theorem coeff_24661 : GPT6FastE2605.fastE2605Coeff1D 24661 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24661 7
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24661 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24661 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24661 (by decide)]
  exact coeff_24661
#print axioms elliptic_coeff_24661

theorem coeff_24669 : GPT6FastE2605.fastE2605Coeff1D 24669 = (-150:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 9 2741
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 24669 =
    GPT6FastE2605.fastE2605Coeff1D 9 *
    GPT6FastE2605.fastE2605Coeff1D 2741 at h
  rw [h, GPT6Coeff1000.coeff_9, GPT6Coeff5000.coeff_2741]
  norm_num
theorem elliptic_coeff_24669 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24669 = (-150:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24669 (by decide)]
  exact coeff_24669
#print axioms elliptic_coeff_24669

theorem coeff_24673 : GPT6FastE2605.fastE2605Coeff1D 24673 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24673 11
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24673 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24673 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24673 (by decide)]
  exact coeff_24673
#print axioms elliptic_coeff_24673

theorem coeff_24677 : GPT6FastE2605.fastE2605Coeff1D 24677 = (62:ℤ) := by decide +kernel
theorem elliptic_coeff_24677 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24677 = (62:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24677 (by decide)]
  exact coeff_24677
#print axioms elliptic_coeff_24677

theorem coeff_24681 : GPT6FastE2605.fastE2605Coeff1D 24681 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24681 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24681 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24681 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24681 (by decide)]
  exact coeff_24681
#print axioms elliptic_coeff_24681

theorem coeff_24689 : GPT6FastE2605.fastE2605Coeff1D 24689 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24689 7
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24689 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24689 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24689 (by decide)]
  exact coeff_24689
#print axioms elliptic_coeff_24689

theorem coeff_24693 : GPT6FastE2605.fastE2605Coeff1D 24693 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24693 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24693 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24693 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24693 (by decide)]
  exact coeff_24693
#print axioms elliptic_coeff_24693

theorem coeff_24697 : GPT6FastE2605.fastE2605Coeff1D 24697 = (38:ℤ) := by decide +kernel
theorem elliptic_coeff_24697 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24697 = (38:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24697 (by decide)]
  exact coeff_24697
#print axioms elliptic_coeff_24697

theorem coeff_24701 : GPT6FastE2605.fastE2605Coeff1D 24701 = (-12:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 17 1453
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 24701 =
    GPT6FastE2605.fastE2605Coeff1D 17 *
    GPT6FastE2605.fastE2605Coeff1D 1453 at h
  rw [h, GPT6Coeff1000.coeff_17, GPT6Coeff5000.coeff_1453]
  norm_num
theorem elliptic_coeff_24701 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24701 = (-12:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24701 (by decide)]
  exact coeff_24701
#print axioms elliptic_coeff_24701

theorem coeff_24709 : GPT6FastE2605.fastE2605Coeff1D 24709 = (-94:ℤ) := by decide +kernel
theorem elliptic_coeff_24709 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24709 = (-94:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24709 (by decide)]
  exact coeff_24709
#print axioms elliptic_coeff_24709

theorem coeff_24713 : GPT6FastE2605.fastE2605Coeff1D 24713 = (-420:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 13 1901
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 24713 =
    GPT6FastE2605.fastE2605Coeff1D 13 *
    GPT6FastE2605.fastE2605Coeff1D 1901 at h
  rw [h, GPT6Coeff1000.coeff_13, GPT6Coeff5000.coeff_1901]
  norm_num
theorem elliptic_coeff_24713 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24713 = (-420:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24713 (by decide)]
  exact coeff_24713
#print axioms elliptic_coeff_24713

end GPT6Coeff25000
