import E2605FastOneDimAllCoefficients
import CMInertZero
import E2605FastMul
import Coeff1000Shard_000
import Coeff1000Shard_001
import Coeff1000Shard_002
import Coeff1000Shard_010
import Coeff5000Shard_017
/-! Genuine E2605 coefficient batch 5001..25000; shard 164.
Candidate integer values from independent UNTRUSTED CSV, but each
single actual LFunction coefficient equality independently kernel checked
via the certified one-dimensional Gaussian integer evaluator.
NO native_decide, no external proof assumptions. -/
namespace GPT6Coeff25000
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem coeff_24717 : GPT6FastE2605.fastE2605Coeff1D 24717 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24717 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24717 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24717 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24717 (by decide)]
  exact coeff_24717
#print axioms elliptic_coeff_24717

theorem coeff_24721 : GPT6FastE2605.fastE2605Coeff1D 24721 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24721 59
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24721 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24721 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24721 (by decide)]
  exact coeff_24721
#print axioms elliptic_coeff_24721

theorem coeff_24729 : GPT6FastE2605.fastE2605Coeff1D 24729 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24729 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24729 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24729 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24729 (by decide)]
  exact coeff_24729
#print axioms elliptic_coeff_24729

theorem coeff_24733 : GPT6FastE2605.fastE2605Coeff1D 24733 = (-246:ℤ) := by decide +kernel
theorem elliptic_coeff_24733 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24733 = (-246:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24733 (by decide)]
  exact coeff_24733
#print axioms elliptic_coeff_24733

theorem coeff_24737 : GPT6FastE2605.fastE2605Coeff1D 24737 = (460:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 29 853
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 24737 =
    GPT6FastE2605.fastE2605Coeff1D 29 *
    GPT6FastE2605.fastE2605Coeff1D 853 at h
  rw [h, GPT6Coeff1000.coeff_29, GPT6Coeff1000.coeff_853]
  norm_num
theorem elliptic_coeff_24737 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24737 = (460:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24737 (by decide)]
  exact coeff_24737
#print axioms elliptic_coeff_24737

theorem coeff_24741 : GPT6FastE2605.fastE2605Coeff1D 24741 = (-258:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 9 2749
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 24741 =
    GPT6FastE2605.fastE2605Coeff1D 9 *
    GPT6FastE2605.fastE2605Coeff1D 2749 at h
  rw [h, GPT6Coeff1000.coeff_9, GPT6Coeff5000.coeff_2749]
  norm_num
theorem elliptic_coeff_24741 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24741 = (-258:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24741 (by decide)]
  exact coeff_24741
#print axioms elliptic_coeff_24741

theorem coeff_24749 : GPT6FastE2605.fastE2605Coeff1D 24749 = (314:ℤ) := by decide +kernel
theorem elliptic_coeff_24749 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24749 = (314:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24749 (by decide)]
  exact coeff_24749
#print axioms elliptic_coeff_24749

theorem coeff_24753 : GPT6FastE2605.fastE2605Coeff1D 24753 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24753 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24753 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24753 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24753 (by decide)]
  exact coeff_24753
#print axioms elliptic_coeff_24753

theorem coeff_24757 : GPT6FastE2605.fastE2605Coeff1D 24757 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24757 19
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24757 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24757 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24757 (by decide)]
  exact coeff_24757
#print axioms elliptic_coeff_24757

theorem coeff_24761 : GPT6FastE2605.fastE2605Coeff1D 24761 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24761 11
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24761 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24761 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24761 (by decide)]
  exact coeff_24761
#print axioms elliptic_coeff_24761

theorem coeff_24769 : GPT6FastE2605.fastE2605Coeff1D 24769 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24769 31
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24769 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24769 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24769 (by decide)]
  exact coeff_24769
#print axioms elliptic_coeff_24769

theorem coeff_24773 : GPT6FastE2605.fastE2605Coeff1D 24773 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24773 7
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24773 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24773 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24773 (by decide)]
  exact coeff_24773
#print axioms elliptic_coeff_24773

theorem coeff_24777 : GPT6FastE2605.fastE2605Coeff1D 24777 = (-42:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 9 2753
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 24777 =
    GPT6FastE2605.fastE2605Coeff1D 9 *
    GPT6FastE2605.fastE2605Coeff1D 2753 at h
  rw [h, GPT6Coeff1000.coeff_9, GPT6Coeff5000.coeff_2753]
  norm_num
theorem elliptic_coeff_24777 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24777 = (-42:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24777 (by decide)]
  exact coeff_24777
#print axioms elliptic_coeff_24777

theorem coeff_24781 : GPT6FastE2605.fastE2605Coeff1D 24781 = (282:ℤ) := by decide +kernel
theorem elliptic_coeff_24781 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24781 = (282:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24781 (by decide)]
  exact coeff_24781
#print axioms elliptic_coeff_24781

theorem coeff_24789 : GPT6FastE2605.fastE2605Coeff1D 24789 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24789 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24789 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24789 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24789 (by decide)]
  exact coeff_24789
#print axioms elliptic_coeff_24789

theorem coeff_24793 : GPT6FastE2605.fastE2605Coeff1D 24793 = (314:ℤ) := by decide +kernel
theorem elliptic_coeff_24793 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24793 = (314:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24793 (by decide)]
  exact coeff_24793
#print axioms elliptic_coeff_24793

theorem coeff_24797 : GPT6FastE2605.fastE2605Coeff1D 24797 = (-396:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 137 181
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 24797 =
    GPT6FastE2605.fastE2605Coeff1D 137 *
    GPT6FastE2605.fastE2605Coeff1D 181 at h
  rw [h, GPT6Coeff1000.coeff_137, GPT6Coeff1000.coeff_181]
  norm_num
theorem elliptic_coeff_24797 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24797 = (-396:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24797 (by decide)]
  exact coeff_24797
#print axioms elliptic_coeff_24797

theorem coeff_24801 : GPT6FastE2605.fastE2605Coeff1D 24801 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24801 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24801 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24801 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24801 (by decide)]
  exact coeff_24801
#print axioms elliptic_coeff_24801

theorem coeff_24809 : GPT6FastE2605.fastE2605Coeff1D 24809 = (-310:ℤ) := by decide +kernel
theorem elliptic_coeff_24809 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24809 = (-310:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24809 (by decide)]
  exact coeff_24809
#print axioms elliptic_coeff_24809

theorem coeff_24813 : GPT6FastE2605.fastE2605Coeff1D 24813 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24813 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24813 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24813 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24813 (by decide)]
  exact coeff_24813
#print axioms elliptic_coeff_24813

theorem coeff_24817 : GPT6FastE2605.fastE2605Coeff1D 24817 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24817 23
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24817 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24817 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24817 (by decide)]
  exact coeff_24817
#print axioms elliptic_coeff_24817

theorem coeff_24821 : GPT6FastE2605.fastE2605Coeff1D 24821 = (178:ℤ) := by decide +kernel
theorem elliptic_coeff_24821 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24821 = (178:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24821 (by decide)]
  exact coeff_24821
#print axioms elliptic_coeff_24821

theorem coeff_24829 : GPT6FastE2605.fastE2605Coeff1D 24829 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24829 7
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24829 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24829 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24829 (by decide)]
  exact coeff_24829
#print axioms elliptic_coeff_24829

theorem coeff_24833 : GPT6FastE2605.fastE2605Coeff1D 24833 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24833 19
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24833 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24833 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24833 (by decide)]
  exact coeff_24833
#print axioms elliptic_coeff_24833

end GPT6Coeff25000
