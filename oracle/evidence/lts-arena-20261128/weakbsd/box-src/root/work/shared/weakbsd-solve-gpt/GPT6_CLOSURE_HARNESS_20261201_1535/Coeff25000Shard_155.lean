import E2605FastOneDimAllCoefficients
import CMInertZero
import E2605FastMul
import Coeff1000Shard_000
import Coeff1000Shard_001
import Coeff1000Shard_002
import Coeff1000Shard_003
import Coeff1000Shard_004
import Coeff1000Shard_007
import Coeff5000Shard_016
/-! Genuine E2605 coefficient batch 5001..25000; shard 155.
Candidate integer values from independent UNTRUSTED CSV, but each
single actual LFunction coefficient equality independently kernel checked
via the certified one-dimensional Gaussian integer evaluator.
NO native_decide, no external proof assumptions. -/
namespace GPT6Coeff25000
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem coeff_23637 : GPT6FastE2605.fastE2605Coeff1D 23637 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23637 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23637 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23637 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23637 (by decide)]
  exact coeff_23637
#print axioms elliptic_coeff_23637

theorem coeff_23641 : GPT6FastE2605.fastE2605Coeff1D 23641 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23641 47
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23641 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23641 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23641 (by decide)]
  exact coeff_23641
#print axioms elliptic_coeff_23641

theorem coeff_23649 : GPT6FastE2605.fastE2605Coeff1D 23649 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23649 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23649 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23649 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23649 (by decide)]
  exact coeff_23649
#print axioms elliptic_coeff_23649

theorem coeff_23653 : GPT6FastE2605.fastE2605Coeff1D 23653 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23653 7
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23653 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23653 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23653 (by decide)]
  exact coeff_23653
#print axioms elliptic_coeff_23653

theorem coeff_23657 : GPT6FastE2605.fastE2605Coeff1D 23657 = (-20:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 41 577
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 23657 =
    GPT6FastE2605.fastE2605Coeff1D 41 *
    GPT6FastE2605.fastE2605Coeff1D 577 at h
  rw [h, GPT6Coeff1000.coeff_41, GPT6Coeff1000.coeff_577]
  norm_num
theorem elliptic_coeff_23657 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23657 = (-20:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23657 (by decide)]
  exact coeff_23657
#print axioms elliptic_coeff_23657

theorem coeff_23661 : GPT6FastE2605.fastE2605Coeff1D 23661 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23661 11
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23661 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23661 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23661 (by decide)]
  exact coeff_23661
#print axioms elliptic_coeff_23661

theorem coeff_23669 : GPT6FastE2605.fastE2605Coeff1D 23669 = (274:ℤ) := by decide +kernel
theorem elliptic_coeff_23669 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23669 = (274:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23669 (by decide)]
  exact coeff_23669
#print axioms elliptic_coeff_23669

theorem coeff_23673 : GPT6FastE2605.fastE2605Coeff1D 23673 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23673 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23673 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23673 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23673 (by decide)]
  exact coeff_23673
#print axioms elliptic_coeff_23673

theorem coeff_23677 : GPT6FastE2605.fastE2605Coeff1D 23677 = (-278:ℤ) := by decide +kernel
theorem elliptic_coeff_23677 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23677 = (-278:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23677 (by decide)]
  exact coeff_23677
#print axioms elliptic_coeff_23677

theorem coeff_23681 : GPT6FastE2605.fastE2605Coeff1D 23681 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23681 7
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23681 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23681 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23681 (by decide)]
  exact coeff_23681
#print axioms elliptic_coeff_23681

theorem coeff_23689 : GPT6FastE2605.fastE2605Coeff1D 23689 = (-234:ℤ) := by decide +kernel
theorem elliptic_coeff_23689 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23689 = (-234:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23689 (by decide)]
  exact coeff_23689
#print axioms elliptic_coeff_23689

theorem coeff_23693 : GPT6FastE2605.fastE2605Coeff1D 23693 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23693 19
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23693 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23693 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23693 (by decide)]
  exact coeff_23693
#print axioms elliptic_coeff_23693

theorem coeff_23697 : GPT6FastE2605.fastE2605Coeff1D 23697 = (258:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 9 2633
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 23697 =
    GPT6FastE2605.fastE2605Coeff1D 9 *
    GPT6FastE2605.fastE2605Coeff1D 2633 at h
  rw [h, GPT6Coeff1000.coeff_9, GPT6Coeff5000.coeff_2633]
  norm_num
theorem elliptic_coeff_23697 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23697 = (258:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23697 (by decide)]
  exact coeff_23697
#print axioms elliptic_coeff_23697

theorem coeff_23701 : GPT6FastE2605.fastE2605Coeff1D 23701 = (572:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 137 173
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 23701 =
    GPT6FastE2605.fastE2605Coeff1D 137 *
    GPT6FastE2605.fastE2605Coeff1D 173 at h
  rw [h, GPT6Coeff1000.coeff_137, GPT6Coeff1000.coeff_173]
  norm_num
theorem elliptic_coeff_23701 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23701 = (572:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23701 (by decide)]
  exact coeff_23701
#print axioms elliptic_coeff_23701

theorem coeff_23709 : GPT6FastE2605.fastE2605Coeff1D 23709 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23709 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23709 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23709 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23709 (by decide)]
  exact coeff_23709
#print axioms elliptic_coeff_23709

theorem coeff_23713 : GPT6FastE2605.fastE2605Coeff1D 23713 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23713 23
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23713 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23713 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23713 (by decide)]
  exact coeff_23713
#print axioms elliptic_coeff_23713

theorem coeff_23717 : GPT6FastE2605.fastE2605Coeff1D 23717 = (-100:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 37 641
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 23717 =
    GPT6FastE2605.fastE2605Coeff1D 37 *
    GPT6FastE2605.fastE2605Coeff1D 641 at h
  rw [h, GPT6Coeff1000.coeff_37, GPT6Coeff1000.coeff_641]
  norm_num
theorem elliptic_coeff_23717 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23717 = (-100:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23717 (by decide)]
  exact coeff_23717
#print axioms elliptic_coeff_23717

theorem coeff_23721 : GPT6FastE2605.fastE2605Coeff1D 23721 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23721 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23721 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23721 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23721 (by decide)]
  exact coeff_23721
#print axioms elliptic_coeff_23721

theorem coeff_23729 : GPT6FastE2605.fastE2605Coeff1D 23729 = (340:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 61 389
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 23729 =
    GPT6FastE2605.fastE2605Coeff1D 61 *
    GPT6FastE2605.fastE2605Coeff1D 389 at h
  rw [h, GPT6Coeff1000.coeff_61, GPT6Coeff1000.coeff_389]
  norm_num
theorem elliptic_coeff_23729 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23729 = (340:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23729 (by decide)]
  exact coeff_23729
#print axioms elliptic_coeff_23729

theorem coeff_23733 : GPT6FastE2605.fastE2605Coeff1D 23733 = (306:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 81 293
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 23733 =
    GPT6FastE2605.fastE2605Coeff1D 81 *
    GPT6FastE2605.fastE2605Coeff1D 293 at h
  rw [h, GPT6Coeff1000.coeff_81, GPT6Coeff1000.coeff_293]
  norm_num
theorem elliptic_coeff_23733 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23733 = (306:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23733 (by decide)]
  exact coeff_23733
#print axioms elliptic_coeff_23733

theorem coeff_23737 : GPT6FastE2605.fastE2605Coeff1D 23737 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23737 7
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23737 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23737 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23737 (by decide)]
  exact coeff_23737
#print axioms elliptic_coeff_23737

theorem coeff_23741 : GPT6FastE2605.fastE2605Coeff1D 23741 = (-10:ℤ) := by decide +kernel
theorem elliptic_coeff_23741 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23741 = (-10:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23741 (by decide)]
  exact coeff_23741
#print axioms elliptic_coeff_23741

theorem coeff_23749 : GPT6FastE2605.fastE2605Coeff1D 23749 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23749 11
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23749 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23749 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23749 (by decide)]
  exact coeff_23749
#print axioms elliptic_coeff_23749

theorem coeff_23753 : GPT6FastE2605.fastE2605Coeff1D 23753 = (-86:ℤ) := by decide +kernel
theorem elliptic_coeff_23753 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23753 = (-86:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23753 (by decide)]
  exact coeff_23753
#print axioms elliptic_coeff_23753

end GPT6Coeff25000
