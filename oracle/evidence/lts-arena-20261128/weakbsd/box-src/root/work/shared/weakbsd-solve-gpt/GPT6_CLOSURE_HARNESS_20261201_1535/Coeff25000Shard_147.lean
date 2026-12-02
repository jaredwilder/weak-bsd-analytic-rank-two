import E2605FastOneDimAllCoefficients
import CMInertZero
import E2605FastMul
import Coeff1000Shard_000
import Coeff1000Shard_001
import Coeff1000Shard_003
import Coeff1000Shard_004
import Coeff1000Shard_007
import Coeff5000Shard_007
import Coeff5000Shard_015
/-! Genuine E2605 coefficient batch 5001..25000; shard 147.
Candidate integer values from independent UNTRUSTED CSV, but each
single actual LFunction coefficient equality independently kernel checked
via the certified one-dimensional Gaussian integer evaluator.
NO native_decide, no external proof assumptions. -/
namespace GPT6Coeff25000
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem coeff_22677 : GPT6FastE2605.fastE2605Coeff1D 22677 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22677 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22677 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22677 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22677 (by decide)]
  exact coeff_22677
#print axioms elliptic_coeff_22677

theorem coeff_22681 : GPT6FastE2605.fastE2605Coeff1D 22681 = (-68:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 37 613
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 22681 =
    GPT6FastE2605.fastE2605Coeff1D 37 *
    GPT6FastE2605.fastE2605Coeff1D 613 at h
  rw [h, GPT6Coeff1000.coeff_37, GPT6Coeff1000.coeff_613]
  norm_num
theorem elliptic_coeff_22681 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22681 = (-68:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22681 (by decide)]
  exact coeff_22681
#print axioms elliptic_coeff_22681

theorem coeff_22689 : GPT6FastE2605.fastE2605Coeff1D 22689 = (210:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 9 2521
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 22689 =
    GPT6FastE2605.fastE2605Coeff1D 9 *
    GPT6FastE2605.fastE2605Coeff1D 2521 at h
  rw [h, GPT6Coeff1000.coeff_9, GPT6Coeff5000.coeff_2521]
  norm_num
theorem elliptic_coeff_22689 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22689 = (210:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22689 (by decide)]
  exact coeff_22689
#print axioms elliptic_coeff_22689

theorem coeff_22693 : GPT6FastE2605.fastE2605Coeff1D 22693 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22693 11
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22693 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22693 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22693 (by decide)]
  exact coeff_22693
#print axioms elliptic_coeff_22693

theorem coeff_22697 : GPT6FastE2605.fastE2605Coeff1D 22697 = (218:ℤ) := by decide +kernel
theorem elliptic_coeff_22697 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22697 = (218:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22697 (by decide)]
  exact coeff_22697
#print axioms elliptic_coeff_22697

theorem coeff_22701 : GPT6FastE2605.fastE2605Coeff1D 22701 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22701 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22701 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22701 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22701 (by decide)]
  exact coeff_22701
#print axioms elliptic_coeff_22701

theorem coeff_22709 : GPT6FastE2605.fastE2605Coeff1D 22709 = (-206:ℤ) := by decide +kernel
theorem elliptic_coeff_22709 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22709 = (-206:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22709 (by decide)]
  exact coeff_22709
#print axioms elliptic_coeff_22709

theorem coeff_22713 : GPT6FastE2605.fastE2605Coeff1D 22713 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22713 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22713 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22713 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22713 (by decide)]
  exact coeff_22713
#print axioms elliptic_coeff_22713

theorem coeff_22717 : GPT6FastE2605.fastE2605Coeff1D 22717 = (-138:ℤ) := by decide +kernel
theorem elliptic_coeff_22717 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22717 = (-138:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22717 (by decide)]
  exact coeff_22717
#print axioms elliptic_coeff_22717

theorem coeff_22721 : GPT6FastE2605.fastE2605Coeff1D 22721 = (-130:ℤ) := by decide +kernel
theorem elliptic_coeff_22721 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22721 = (-130:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22721 (by decide)]
  exact coeff_22721
#print axioms elliptic_coeff_22721

theorem coeff_22729 : GPT6FastE2605.fastE2605Coeff1D 22729 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22729 7
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22729 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22729 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22729 (by decide)]
  exact coeff_22729
#print axioms elliptic_coeff_22729

theorem coeff_22733 : GPT6FastE2605.fastE2605Coeff1D 22733 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22733 127
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22733 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22733 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22733 (by decide)]
  exact coeff_22733
#print axioms elliptic_coeff_22733

theorem coeff_22737 : GPT6FastE2605.fastE2605Coeff1D 22737 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22737 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22737 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22737 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22737 (by decide)]
  exact coeff_22737
#print axioms elliptic_coeff_22737

theorem coeff_22741 : GPT6FastE2605.fastE2605Coeff1D 22741 = (-242:ℤ) := by decide +kernel
theorem elliptic_coeff_22741 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22741 = (-242:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22741 (by decide)]
  exact coeff_22741
#print axioms elliptic_coeff_22741

theorem coeff_22749 : GPT6FastE2605.fastE2605Coeff1D 22749 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22749 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22749 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22749 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22749 (by decide)]
  exact coeff_22749
#print axioms elliptic_coeff_22749

theorem coeff_22753 : GPT6FastE2605.fastE2605Coeff1D 22753 = (-140:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 61 373
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 22753 =
    GPT6FastE2605.fastE2605Coeff1D 61 *
    GPT6FastE2605.fastE2605Coeff1D 373 at h
  rw [h, GPT6Coeff1000.coeff_61, GPT6Coeff1000.coeff_373]
  norm_num
theorem elliptic_coeff_22753 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22753 = (-140:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22753 (by decide)]
  exact coeff_22753
#print axioms elliptic_coeff_22753

theorem coeff_22757 : GPT6FastE2605.fastE2605Coeff1D 22757 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22757 7
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22757 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22757 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22757 (by decide)]
  exact coeff_22757
#print axioms elliptic_coeff_22757

theorem coeff_22761 : GPT6FastE2605.fastE2605Coeff1D 22761 = (-90:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 81 281
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 22761 =
    GPT6FastE2605.fastE2605Coeff1D 81 *
    GPT6FastE2605.fastE2605Coeff1D 281 at h
  rw [h, GPT6Coeff1000.coeff_81, GPT6Coeff1000.coeff_281]
  norm_num
theorem elliptic_coeff_22761 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22761 = (-90:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22761 (by decide)]
  exact coeff_22761
#print axioms elliptic_coeff_22761

theorem coeff_22769 : GPT6FastE2605.fastE2605Coeff1D 22769 = (226:ℤ) := by decide +kernel
theorem elliptic_coeff_22769 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22769 = (226:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22769 (by decide)]
  exact coeff_22769
#print axioms elliptic_coeff_22769

theorem coeff_22773 : GPT6FastE2605.fastE2605Coeff1D 22773 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22773 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22773 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22773 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22773 (by decide)]
  exact coeff_22773
#print axioms elliptic_coeff_22773

theorem coeff_22777 : GPT6FastE2605.fastE2605Coeff1D 22777 = (298:ℤ) := by decide +kernel
theorem elliptic_coeff_22777 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22777 = (298:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22777 (by decide)]
  exact coeff_22777
#print axioms elliptic_coeff_22777

theorem coeff_22781 : GPT6FastE2605.fastE2605Coeff1D 22781 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22781 11
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22781 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22781 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22781 (by decide)]
  exact coeff_22781
#print axioms elliptic_coeff_22781

theorem coeff_22789 : GPT6FastE2605.fastE2605Coeff1D 22789 = (324:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 13 1753
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 22789 =
    GPT6FastE2605.fastE2605Coeff1D 13 *
    GPT6FastE2605.fastE2605Coeff1D 1753 at h
  rw [h, GPT6Coeff1000.coeff_13, GPT6Coeff5000.coeff_1753]
  norm_num
theorem elliptic_coeff_22789 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22789 = (324:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22789 (by decide)]
  exact coeff_22789
#print axioms elliptic_coeff_22789

theorem coeff_22793 : GPT6FastE2605.fastE2605Coeff1D 22793 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22793 23
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22793 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22793 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22793 (by decide)]
  exact coeff_22793
#print axioms elliptic_coeff_22793

end GPT6Coeff25000
