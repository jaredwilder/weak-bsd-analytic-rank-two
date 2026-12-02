import E2605FastOneDimAllCoefficients
import CMInertZero
import E2605FastMul
import Coeff1000Shard_000
import Coeff1000Shard_001
import Coeff1000Shard_003
import Coeff1000Shard_006
import Coeff1000Shard_007
import Coeff5000Shard_015
/-! Genuine E2605 coefficient batch 5001..25000; shard 148.
Candidate integer values from independent UNTRUSTED CSV, but each
single actual LFunction coefficient equality independently kernel checked
via the certified one-dimensional Gaussian integer evaluator.
NO native_decide, no external proof assumptions. -/
namespace GPT6Coeff25000
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem coeff_22797 : GPT6FastE2605.fastE2605Coeff1D 22797 = (84:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 9 2533
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 22797 =
    GPT6FastE2605.fastE2605Coeff1D 9 *
    GPT6FastE2605.fastE2605Coeff1D 2533 at h
  rw [h, GPT6Coeff1000.coeff_9, GPT6Coeff5000.coeff_2533]
  norm_num
theorem elliptic_coeff_22797 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22797 = (84:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22797 (by decide)]
  exact coeff_22797
#print axioms elliptic_coeff_22797

theorem coeff_22801 : GPT6FastE2605.fastE2605Coeff1D 22801 = (-151:ℤ) := by decide +kernel
theorem elliptic_coeff_22801 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22801 = (-151:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22801 (by decide)]
  exact coeff_22801
#print axioms elliptic_coeff_22801

theorem coeff_22809 : GPT6FastE2605.fastE2605Coeff1D 22809 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22809 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22809 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22809 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22809 (by decide)]
  exact coeff_22809
#print axioms elliptic_coeff_22809

theorem coeff_22813 : GPT6FastE2605.fastE2605Coeff1D 22813 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22813 7
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22813 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22813 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22813 (by decide)]
  exact coeff_22813
#print axioms elliptic_coeff_22813

theorem coeff_22817 : GPT6FastE2605.fastE2605Coeff1D 22817 = (-302:ℤ) := by decide +kernel
theorem elliptic_coeff_22817 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22817 = (-302:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22817 (by decide)]
  exact coeff_22817
#print axioms elliptic_coeff_22817

theorem coeff_22821 : GPT6FastE2605.fastE2605Coeff1D 22821 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22821 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22821 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22821 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22821 (by decide)]
  exact coeff_22821
#print axioms elliptic_coeff_22821

theorem coeff_22829 : GPT6FastE2605.fastE2605Coeff1D 22829 = (-76:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 37 617
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 22829 =
    GPT6FastE2605.fastE2605Coeff1D 37 *
    GPT6FastE2605.fastE2605Coeff1D 617 at h
  rw [h, GPT6Coeff1000.coeff_37, GPT6Coeff1000.coeff_617]
  norm_num
theorem elliptic_coeff_22829 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22829 = (-76:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22829 (by decide)]
  exact coeff_22829
#print axioms elliptic_coeff_22829

theorem coeff_22833 : GPT6FastE2605.fastE2605Coeff1D 22833 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22833 43
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22833 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22833 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22833 (by decide)]
  exact coeff_22833
#print axioms elliptic_coeff_22833

theorem coeff_22837 : GPT6FastE2605.fastE2605Coeff1D 22837 = (380:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 41 557
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 22837 =
    GPT6FastE2605.fastE2605Coeff1D 41 *
    GPT6FastE2605.fastE2605Coeff1D 557 at h
  rw [h, GPT6Coeff1000.coeff_41, GPT6Coeff1000.coeff_557]
  norm_num
theorem elliptic_coeff_22837 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22837 = (380:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22837 (by decide)]
  exact coeff_22837
#print axioms elliptic_coeff_22837

theorem coeff_22841 : GPT6FastE2605.fastE2605Coeff1D 22841 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22841 7
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22841 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22841 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22841 (by decide)]
  exact coeff_22841
#print axioms elliptic_coeff_22841

theorem coeff_22849 : GPT6FastE2605.fastE2605Coeff1D 22849 = (156:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 73 313
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 22849 =
    GPT6FastE2605.fastE2605Coeff1D 73 *
    GPT6FastE2605.fastE2605Coeff1D 313 at h
  rw [h, GPT6Coeff1000.coeff_73, GPT6Coeff1000.coeff_313]
  norm_num
theorem elliptic_coeff_22849 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22849 = (156:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22849 (by decide)]
  exact coeff_22849
#print axioms elliptic_coeff_22849

theorem coeff_22853 : GPT6FastE2605.fastE2605Coeff1D 22853 = (-254:ℤ) := by decide +kernel
theorem elliptic_coeff_22853 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22853 = (-254:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22853 (by decide)]
  exact coeff_22853
#print axioms elliptic_coeff_22853

theorem coeff_22857 : GPT6FastE2605.fastE2605Coeff1D 22857 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22857 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22857 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22857 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22857 (by decide)]
  exact coeff_22857
#print axioms elliptic_coeff_22857

theorem coeff_22861 : GPT6FastE2605.fastE2605Coeff1D 22861 = (-38:ℤ) := by decide +kernel
theorem elliptic_coeff_22861 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22861 = (-38:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22861 (by decide)]
  exact coeff_22861
#print axioms elliptic_coeff_22861

theorem coeff_22869 : GPT6FastE2605.fastE2605Coeff1D 22869 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22869 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22869 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22869 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22869 (by decide)]
  exact coeff_22869
#print axioms elliptic_coeff_22869

theorem coeff_22873 : GPT6FastE2605.fastE2605Coeff1D 22873 = (-20:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 89 257
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 22873 =
    GPT6FastE2605.fastE2605Coeff1D 89 *
    GPT6FastE2605.fastE2605Coeff1D 257 at h
  rw [h, GPT6Coeff1000.coeff_89, GPT6Coeff1000.coeff_257]
  norm_num
theorem elliptic_coeff_22873 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22873 = (-20:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22873 (by decide)]
  exact coeff_22873
#print axioms elliptic_coeff_22873

theorem coeff_22877 : GPT6FastE2605.fastE2605Coeff1D 22877 = (298:ℤ) := by decide +kernel
theorem elliptic_coeff_22877 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22877 = (298:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22877 (by decide)]
  exact coeff_22877
#print axioms elliptic_coeff_22877

theorem coeff_22881 : GPT6FastE2605.fastE2605Coeff1D 22881 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22881 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22881 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22881 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22881 (by decide)]
  exact coeff_22881
#print axioms elliptic_coeff_22881

theorem coeff_22889 : GPT6FastE2605.fastE2605Coeff1D 22889 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22889 47
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22889 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22889 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22889 (by decide)]
  exact coeff_22889
#print axioms elliptic_coeff_22889

theorem coeff_22893 : GPT6FastE2605.fastE2605Coeff1D 22893 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22893 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22893 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22893 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22893 (by decide)]
  exact coeff_22893
#print axioms elliptic_coeff_22893

theorem coeff_22897 : GPT6FastE2605.fastE2605Coeff1D 22897 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22897 7
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22897 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22897 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22897 (by decide)]
  exact coeff_22897
#print axioms elliptic_coeff_22897

theorem coeff_22901 : GPT6FastE2605.fastE2605Coeff1D 22901 = (-302:ℤ) := by decide +kernel
theorem elliptic_coeff_22901 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22901 = (-302:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22901 (by decide)]
  exact coeff_22901
#print axioms elliptic_coeff_22901

theorem coeff_22909 : GPT6FastE2605.fastE2605Coeff1D 22909 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22909 31
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22909 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22909 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22909 (by decide)]
  exact coeff_22909
#print axioms elliptic_coeff_22909

theorem coeff_22913 : GPT6FastE2605.fastE2605Coeff1D 22913 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22913 11
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22913 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22913 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22913 (by decide)]
  exact coeff_22913
#print axioms elliptic_coeff_22913

end GPT6Coeff25000
