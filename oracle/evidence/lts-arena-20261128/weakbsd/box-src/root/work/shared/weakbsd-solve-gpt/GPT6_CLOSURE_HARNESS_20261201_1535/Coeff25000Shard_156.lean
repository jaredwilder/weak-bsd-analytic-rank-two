import E2605FastOneDimAllCoefficients
import CMInertZero
import E2605FastMul
import Coeff1000Shard_000
import Coeff1000Shard_001
import Coeff1000Shard_002
import Coeff1000Shard_005
import Coeff1000Shard_010
/-! Genuine E2605 coefficient batch 5001..25000; shard 156.
Candidate integer values from independent UNTRUSTED CSV, but each
single actual LFunction coefficient equality independently kernel checked
via the certified one-dimensional Gaussian integer evaluator.
NO native_decide, no external proof assumptions. -/
namespace GPT6Coeff25000
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem coeff_23757 : GPT6FastE2605.fastE2605Coeff1D 23757 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23757 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23757 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23757 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23757 (by decide)]
  exact coeff_23757
#print axioms elliptic_coeff_23757

theorem coeff_23761 : GPT6FastE2605.fastE2605Coeff1D 23761 = (110:ℤ) := by decide +kernel
theorem elliptic_coeff_23761 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23761 = (110:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23761 (by decide)]
  exact coeff_23761
#print axioms elliptic_coeff_23761

theorem coeff_23769 : GPT6FastE2605.fastE2605Coeff1D 23769 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23769 19
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23769 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23769 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23769 (by decide)]
  exact coeff_23769
#print axioms elliptic_coeff_23769

theorem coeff_23773 : GPT6FastE2605.fastE2605Coeff1D 23773 = (-266:ℤ) := by decide +kernel
theorem elliptic_coeff_23773 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23773 = (-266:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23773 (by decide)]
  exact coeff_23773
#print axioms elliptic_coeff_23773

theorem coeff_23777 : GPT6FastE2605.fastE2605Coeff1D 23777 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23777 31
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23777 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23777 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23777 (by decide)]
  exact coeff_23777
#print axioms elliptic_coeff_23777

theorem coeff_23781 : GPT6FastE2605.fastE2605Coeff1D 23781 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23781 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23781 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23781 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23781 (by decide)]
  exact coeff_23781
#print axioms elliptic_coeff_23781

theorem coeff_23789 : GPT6FastE2605.fastE2605Coeff1D 23789 = (-166:ℤ) := by decide +kernel
theorem elliptic_coeff_23789 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23789 = (-166:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23789 (by decide)]
  exact coeff_23789
#print axioms elliptic_coeff_23789

theorem coeff_23793 : GPT6FastE2605.fastE2605Coeff1D 23793 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23793 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23793 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23793 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23793 (by decide)]
  exact coeff_23793
#print axioms elliptic_coeff_23793

theorem coeff_23797 : GPT6FastE2605.fastE2605Coeff1D 23797 = (196:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 53 449
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 23797 =
    GPT6FastE2605.fastE2605Coeff1D 53 *
    GPT6FastE2605.fastE2605Coeff1D 449 at h
  rw [h, GPT6Coeff1000.coeff_53, GPT6Coeff1000.coeff_449]
  norm_num
theorem elliptic_coeff_23797 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23797 = (196:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23797 (by decide)]
  exact coeff_23797
#print axioms elliptic_coeff_23797

theorem coeff_23801 : GPT6FastE2605.fastE2605Coeff1D 23801 = (-298:ℤ) := by decide +kernel
theorem elliptic_coeff_23801 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23801 = (-298:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23801 (by decide)]
  exact coeff_23801
#print axioms elliptic_coeff_23801

theorem coeff_23809 : GPT6FastE2605.fastE2605Coeff1D 23809 = (-500:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 29 821
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 23809 =
    GPT6FastE2605.fastE2605Coeff1D 29 *
    GPT6FastE2605.fastE2605Coeff1D 821 at h
  rw [h, GPT6Coeff1000.coeff_29, GPT6Coeff1000.coeff_821]
  norm_num
theorem elliptic_coeff_23809 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23809 = (-500:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23809 (by decide)]
  exact coeff_23809
#print axioms elliptic_coeff_23809

theorem coeff_23813 : GPT6FastE2605.fastE2605Coeff1D 23813 = (286:ℤ) := by decide +kernel
theorem elliptic_coeff_23813 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23813 = (286:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23813 (by decide)]
  exact coeff_23813
#print axioms elliptic_coeff_23813

theorem coeff_23817 : GPT6FastE2605.fastE2605Coeff1D 23817 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23817 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23817 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23817 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23817 (by decide)]
  exact coeff_23817
#print axioms elliptic_coeff_23817

theorem coeff_23821 : GPT6FastE2605.fastE2605Coeff1D 23821 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23821 7
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23821 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23821 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23821 (by decide)]
  exact coeff_23821
#print axioms elliptic_coeff_23821

theorem coeff_23829 : GPT6FastE2605.fastE2605Coeff1D 23829 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23829 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23829 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23829 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23829 (by decide)]
  exact coeff_23829
#print axioms elliptic_coeff_23829

theorem coeff_23833 : GPT6FastE2605.fastE2605Coeff1D 23833 = (54:ℤ) := by decide +kernel
theorem elliptic_coeff_23833 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23833 = (54:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23833 (by decide)]
  exact coeff_23833
#print axioms elliptic_coeff_23833

theorem coeff_23837 : GPT6FastE2605.fastE2605Coeff1D 23837 = (-22:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 121 197
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 23837 =
    GPT6FastE2605.fastE2605Coeff1D 121 *
    GPT6FastE2605.fastE2605Coeff1D 197 at h
  rw [h, GPT6Coeff1000.coeff_121, GPT6Coeff1000.coeff_197]
  norm_num
theorem elliptic_coeff_23837 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23837 = (-22:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23837 (by decide)]
  exact coeff_23837
#print axioms elliptic_coeff_23837

theorem coeff_23841 : GPT6FastE2605.fastE2605Coeff1D 23841 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23841 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23841 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23841 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23841 (by decide)]
  exact coeff_23841
#print axioms elliptic_coeff_23841

theorem coeff_23849 : GPT6FastE2605.fastE2605Coeff1D 23849 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23849 7
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23849 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23849 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23849 (by decide)]
  exact coeff_23849
#print axioms elliptic_coeff_23849

theorem coeff_23853 : GPT6FastE2605.fastE2605Coeff1D 23853 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23853 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23853 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23853 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23853 (by decide)]
  exact coeff_23853
#print axioms elliptic_coeff_23853

theorem coeff_23857 : GPT6FastE2605.fastE2605Coeff1D 23857 = (242:ℤ) := by decide +kernel
theorem elliptic_coeff_23857 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23857 = (242:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23857 (by decide)]
  exact coeff_23857
#print axioms elliptic_coeff_23857

theorem coeff_23861 : GPT6FastE2605.fastE2605Coeff1D 23861 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23861 107
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23861 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23861 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23861 (by decide)]
  exact coeff_23861
#print axioms elliptic_coeff_23861

theorem coeff_23869 : GPT6FastE2605.fastE2605Coeff1D 23869 = (-74:ℤ) := by decide +kernel
theorem elliptic_coeff_23869 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23869 = (-74:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23869 (by decide)]
  exact coeff_23869
#print axioms elliptic_coeff_23869

theorem coeff_23873 : GPT6FastE2605.fastE2605Coeff1D 23873 = (-254:ℤ) := by decide +kernel
theorem elliptic_coeff_23873 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23873 = (-254:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23873 (by decide)]
  exact coeff_23873
#print axioms elliptic_coeff_23873

end GPT6Coeff25000
