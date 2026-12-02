import E2605FastOneDimAllCoefficients
import CMInertZero
import E2605FastMul
import Coeff1000Shard_000
import Coeff1000Shard_001
import Coeff1000Shard_003
import Coeff1000Shard_005
import Coeff1000Shard_006
import Coeff1000Shard_008
import Coeff1000Shard_010
import Coeff5000Shard_009
/-! Genuine E2605 coefficient batch 5001..25000; shard 165.
Candidate integer values from independent UNTRUSTED CSV, but each
single actual LFunction coefficient equality independently kernel checked
via the certified one-dimensional Gaussian integer evaluator.
NO native_decide, no external proof assumptions. -/
namespace GPT6Coeff25000
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem coeff_24837 : GPT6FastE2605.fastE2605Coeff1D 24837 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24837 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24837 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24837 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24837 (by decide)]
  exact coeff_24837
#print axioms elliptic_coeff_24837

theorem coeff_24841 : GPT6FastE2605.fastE2605Coeff1D 24841 = (-250:ℤ) := by decide +kernel
theorem elliptic_coeff_24841 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24841 = (-250:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24841 (by decide)]
  exact coeff_24841
#print axioms elliptic_coeff_24841

theorem coeff_24849 : GPT6FastE2605.fastE2605Coeff1D 24849 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24849 11
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24849 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24849 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24849 (by decide)]
  exact coeff_24849
#print axioms elliptic_coeff_24849

theorem coeff_24853 : GPT6FastE2605.fastE2605Coeff1D 24853 = (580:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 29 857
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 24853 =
    GPT6FastE2605.fastE2605Coeff1D 29 *
    GPT6FastE2605.fastE2605Coeff1D 857 at h
  rw [h, GPT6Coeff1000.coeff_29, GPT6Coeff1000.coeff_857]
  norm_num
theorem elliptic_coeff_24853 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24853 = (580:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24853 (by decide)]
  exact coeff_24853
#print axioms elliptic_coeff_24853

theorem coeff_24857 : GPT6FastE2605.fastE2605Coeff1D 24857 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24857 7
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24857 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24857 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24857 (by decide)]
  exact coeff_24857
#print axioms elliptic_coeff_24857

theorem coeff_24861 : GPT6FastE2605.fastE2605Coeff1D 24861 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24861 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24861 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24861 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24861 (by decide)]
  exact coeff_24861
#print axioms elliptic_coeff_24861

theorem coeff_24869 : GPT6FastE2605.fastE2605Coeff1D 24869 = (516:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 13 1913
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 24869 =
    GPT6FastE2605.fastE2605Coeff1D 13 *
    GPT6FastE2605.fastE2605Coeff1D 1913 at h
  rw [h, GPT6Coeff1000.coeff_13, GPT6Coeff5000.coeff_1913]
  norm_num
theorem elliptic_coeff_24869 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24869 = (516:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24869 (by decide)]
  exact coeff_24869
#print axioms elliptic_coeff_24869

theorem coeff_24873 : GPT6FastE2605.fastE2605Coeff1D 24873 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24873 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24873 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24873 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24873 (by decide)]
  exact coeff_24873
#print axioms elliptic_coeff_24873

theorem coeff_24877 : GPT6FastE2605.fastE2605Coeff1D 24877 = (-218:ℤ) := by decide +kernel
theorem elliptic_coeff_24877 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24877 = (-218:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24877 (by decide)]
  exact coeff_24877
#print axioms elliptic_coeff_24877

theorem coeff_24881 : GPT6FastE2605.fastE2605Coeff1D 24881 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24881 139
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24881 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24881 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24881 (by decide)]
  exact coeff_24881
#print axioms elliptic_coeff_24881

theorem coeff_24889 : GPT6FastE2605.fastE2605Coeff1D 24889 = (-230:ℤ) := by decide +kernel
theorem elliptic_coeff_24889 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24889 = (-230:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24889 (by decide)]
  exact coeff_24889
#print axioms elliptic_coeff_24889

theorem coeff_24893 : GPT6FastE2605.fastE2605Coeff1D 24893 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24893 11
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24893 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24893 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24893 (by decide)]
  exact coeff_24893
#print axioms elliptic_coeff_24893

theorem coeff_24897 : GPT6FastE2605.fastE2605Coeff1D 24897 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24897 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24897 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24897 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24897 (by decide)]
  exact coeff_24897
#print axioms elliptic_coeff_24897

theorem coeff_24901 : GPT6FastE2605.fastE2605Coeff1D 24901 = (-92:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 37 673
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 24901 =
    GPT6FastE2605.fastE2605Coeff1D 37 *
    GPT6FastE2605.fastE2605Coeff1D 673 at h
  rw [h, GPT6Coeff1000.coeff_37, GPT6Coeff1000.coeff_673]
  norm_num
theorem elliptic_coeff_24901 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24901 = (-92:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24901 (by decide)]
  exact coeff_24901
#print axioms elliptic_coeff_24901

theorem coeff_24909 : GPT6FastE2605.fastE2605Coeff1D 24909 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24909 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24909 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24909 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24909 (by decide)]
  exact coeff_24909
#print axioms elliptic_coeff_24909

theorem coeff_24913 : GPT6FastE2605.fastE2605Coeff1D 24913 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24913 7
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24913 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24913 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24913 (by decide)]
  exact coeff_24913
#print axioms elliptic_coeff_24913

theorem coeff_24917 : GPT6FastE2605.fastE2605Coeff1D 24917 = (302:ℤ) := by decide +kernel
theorem elliptic_coeff_24917 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24917 = (302:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24917 (by decide)]
  exact coeff_24917
#print axioms elliptic_coeff_24917

theorem coeff_24921 : GPT6FastE2605.fastE2605Coeff1D 24921 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24921 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24921 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24921 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24921 (by decide)]
  exact coeff_24921
#print axioms elliptic_coeff_24921

theorem coeff_24929 : GPT6FastE2605.fastE2605Coeff1D 24929 = (-36:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 97 257
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 24929 =
    GPT6FastE2605.fastE2605Coeff1D 97 *
    GPT6FastE2605.fastE2605Coeff1D 257 at h
  rw [h, GPT6Coeff1000.coeff_97, GPT6Coeff1000.coeff_257]
  norm_num
theorem elliptic_coeff_24929 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24929 = (-36:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24929 (by decide)]
  exact coeff_24929
#print axioms elliptic_coeff_24929

theorem coeff_24933 : GPT6FastE2605.fastE2605Coeff1D 24933 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24933 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24933 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24933 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24933 (by decide)]
  exact coeff_24933
#print axioms elliptic_coeff_24933

theorem coeff_24937 : GPT6FastE2605.fastE2605Coeff1D 24937 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24937 11
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24937 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24937 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24937 (by decide)]
  exact coeff_24937
#print axioms elliptic_coeff_24937

theorem coeff_24941 : GPT6FastE2605.fastE2605Coeff1D 24941 = (-70:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 49 509
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 24941 =
    GPT6FastE2605.fastE2605Coeff1D 49 *
    GPT6FastE2605.fastE2605Coeff1D 509 at h
  rw [h, GPT6Coeff1000.coeff_49, GPT6Coeff1000.coeff_509]
  norm_num
theorem elliptic_coeff_24941 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24941 = (-70:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24941 (by decide)]
  exact coeff_24941
#print axioms elliptic_coeff_24941

theorem coeff_24949 : GPT6FastE2605.fastE2605Coeff1D 24949 = (60:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 61 409
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 24949 =
    GPT6FastE2605.fastE2605Coeff1D 61 *
    GPT6FastE2605.fastE2605Coeff1D 409 at h
  rw [h, GPT6Coeff1000.coeff_61, GPT6Coeff1000.coeff_409]
  norm_num
theorem elliptic_coeff_24949 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24949 = (60:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24949 (by decide)]
  exact coeff_24949
#print axioms elliptic_coeff_24949

theorem coeff_24953 : GPT6FastE2605.fastE2605Coeff1D 24953 = (86:ℤ) := by decide +kernel
theorem elliptic_coeff_24953 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24953 = (86:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24953 (by decide)]
  exact coeff_24953
#print axioms elliptic_coeff_24953

end GPT6Coeff25000
