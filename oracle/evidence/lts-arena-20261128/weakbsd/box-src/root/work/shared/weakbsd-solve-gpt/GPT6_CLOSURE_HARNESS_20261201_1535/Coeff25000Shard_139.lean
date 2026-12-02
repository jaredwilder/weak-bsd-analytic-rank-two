import E2605FastOneDimAllCoefficients
import CMInertZero
import E2605FastMul
import Coeff1000Shard_000
import Coeff1000Shard_001
import Coeff1000Shard_002
import Coeff1000Shard_003
import Coeff5000Shard_014
/-! Genuine E2605 coefficient batch 5001..25000; shard 139.
Candidate integer values from independent UNTRUSTED CSV, but each
single actual LFunction coefficient equality independently kernel checked
via the certified one-dimensional Gaussian integer evaluator.
NO native_decide, no external proof assumptions. -/
namespace GPT6Coeff25000
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem coeff_21717 : GPT6FastE2605.fastE2605Coeff1D 21717 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 21717 19
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_21717 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21717 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21717 (by decide)]
  exact coeff_21717
#print axioms elliptic_coeff_21717

theorem coeff_21721 : GPT6FastE2605.fastE2605Coeff1D 21721 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 21721 7
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_21721 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21721 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21721 (by decide)]
  exact coeff_21721
#print axioms elliptic_coeff_21721

theorem coeff_21729 : GPT6FastE2605.fastE2605Coeff1D 21729 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 21729 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_21729 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21729 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21729 (by decide)]
  exact coeff_21729
#print axioms elliptic_coeff_21729

theorem coeff_21733 : GPT6FastE2605.fastE2605Coeff1D 21733 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 21733 103
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_21733 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21733 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21733 (by decide)]
  exact coeff_21733
#print axioms elliptic_coeff_21733

theorem coeff_21737 : GPT6FastE2605.fastE2605Coeff1D 21737 = (182:ℤ) := by decide +kernel
theorem elliptic_coeff_21737 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21737 = (182:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21737 (by decide)]
  exact coeff_21737
#print axioms elliptic_coeff_21737

theorem coeff_21741 : GPT6FastE2605.fastE2605Coeff1D 21741 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 21741 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_21741 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21741 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21741 (by decide)]
  exact coeff_21741
#print axioms elliptic_coeff_21741

theorem coeff_21749 : GPT6FastE2605.fastE2605Coeff1D 21749 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 21749 7
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_21749 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21749 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21749 (by decide)]
  exact coeff_21749
#print axioms elliptic_coeff_21749

theorem coeff_21753 : GPT6FastE2605.fastE2605Coeff1D 21753 = (294:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 9 2417
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 21753 =
    GPT6FastE2605.fastE2605Coeff1D 9 *
    GPT6FastE2605.fastE2605Coeff1D 2417 at h
  rw [h, GPT6Coeff1000.coeff_9, GPT6Coeff5000.coeff_2417]
  norm_num
theorem elliptic_coeff_21753 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21753 = (294:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21753 (by decide)]
  exact coeff_21753
#print axioms elliptic_coeff_21753

theorem coeff_21757 : GPT6FastE2605.fastE2605Coeff1D 21757 = (42:ℤ) := by decide +kernel
theorem elliptic_coeff_21757 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21757 = (42:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21757 (by decide)]
  exact coeff_21757
#print axioms elliptic_coeff_21757

theorem coeff_21761 : GPT6FastE2605.fastE2605Coeff1D 21761 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 21761 47
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_21761 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21761 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21761 (by decide)]
  exact coeff_21761
#print axioms elliptic_coeff_21761

theorem coeff_21769 : GPT6FastE2605.fastE2605Coeff1D 21769 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 21769 11
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_21769 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21769 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21769 (by decide)]
  exact coeff_21769
#print axioms elliptic_coeff_21769

theorem coeff_21773 : GPT6FastE2605.fastE2605Coeff1D 21773 = (166:ℤ) := by decide +kernel
theorem elliptic_coeff_21773 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21773 = (166:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21773 (by decide)]
  exact coeff_21773
#print axioms elliptic_coeff_21773

theorem coeff_21777 : GPT6FastE2605.fastE2605Coeff1D 21777 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 21777 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_21777 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21777 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21777 (by decide)]
  exact coeff_21777
#print axioms elliptic_coeff_21777

theorem coeff_21781 : GPT6FastE2605.fastE2605Coeff1D 21781 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 21781 23
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_21781 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21781 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21781 (by decide)]
  exact coeff_21781
#print axioms elliptic_coeff_21781

theorem coeff_21789 : GPT6FastE2605.fastE2605Coeff1D 21789 = (234:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 81 269
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 21789 =
    GPT6FastE2605.fastE2605Coeff1D 81 *
    GPT6FastE2605.fastE2605Coeff1D 269 at h
  rw [h, GPT6Coeff1000.coeff_81, GPT6Coeff1000.coeff_269]
  norm_num
theorem elliptic_coeff_21789 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21789 = (234:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21789 (by decide)]
  exact coeff_21789
#print axioms elliptic_coeff_21789

theorem coeff_21793 : GPT6FastE2605.fastE2605Coeff1D 21793 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 21793 19
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_21793 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21793 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21793 (by decide)]
  exact coeff_21793
#print axioms elliptic_coeff_21793

theorem coeff_21797 : GPT6FastE2605.fastE2605Coeff1D 21797 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 21797 71
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_21797 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21797 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21797 (by decide)]
  exact coeff_21797
#print axioms elliptic_coeff_21797

theorem coeff_21801 : GPT6FastE2605.fastE2605Coeff1D 21801 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 21801 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_21801 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21801 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21801 (by decide)]
  exact coeff_21801
#print axioms elliptic_coeff_21801

theorem coeff_21809 : GPT6FastE2605.fastE2605Coeff1D 21809 = (-196:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 113 193
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 21809 =
    GPT6FastE2605.fastE2605Coeff1D 113 *
    GPT6FastE2605.fastE2605Coeff1D 193 at h
  rw [h, GPT6Coeff1000.coeff_113, GPT6Coeff1000.coeff_193]
  norm_num
theorem elliptic_coeff_21809 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21809 = (-196:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21809 (by decide)]
  exact coeff_21809
#print axioms elliptic_coeff_21809

theorem coeff_21813 : GPT6FastE2605.fastE2605Coeff1D 21813 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 21813 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_21813 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21813 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21813 (by decide)]
  exact coeff_21813
#print axioms elliptic_coeff_21813

theorem coeff_21817 : GPT6FastE2605.fastE2605Coeff1D 21817 = (-282:ℤ) := by decide +kernel
theorem elliptic_coeff_21817 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21817 = (-282:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21817 (by decide)]
  exact coeff_21817
#print axioms elliptic_coeff_21817

theorem coeff_21821 : GPT6FastE2605.fastE2605Coeff1D 21821 = (-278:ℤ) := by decide +kernel
theorem elliptic_coeff_21821 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21821 = (-278:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21821 (by decide)]
  exact coeff_21821
#print axioms elliptic_coeff_21821

theorem coeff_21829 : GPT6FastE2605.fastE2605Coeff1D 21829 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 21829 83
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_21829 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21829 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21829 (by decide)]
  exact coeff_21829
#print axioms elliptic_coeff_21829

theorem coeff_21833 : GPT6FastE2605.fastE2605Coeff1D 21833 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 21833 7
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_21833 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21833 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21833 (by decide)]
  exact coeff_21833
#print axioms elliptic_coeff_21833

end GPT6Coeff25000
