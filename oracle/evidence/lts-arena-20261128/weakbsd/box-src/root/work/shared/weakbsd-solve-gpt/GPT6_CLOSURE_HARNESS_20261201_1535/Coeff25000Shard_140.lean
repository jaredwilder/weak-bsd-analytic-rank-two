import E2605FastOneDimAllCoefficients
import CMInertZero
import E2605FastMul
import Coeff1000Shard_000
import Coeff1000Shard_001
import Coeff1000Shard_002
import Coeff1000Shard_007
import Coeff1000Shard_009
import Coeff5000Shard_002
import Coeff5000Shard_006
import Coeff5000Shard_014
/-! Genuine E2605 coefficient batch 5001..25000; shard 140.
Candidate integer values from independent UNTRUSTED CSV, but each
single actual LFunction coefficient equality independently kernel checked
via the certified one-dimensional Gaussian integer evaluator.
NO native_decide, no external proof assumptions. -/
namespace GPT6Coeff25000
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem coeff_21837 : GPT6FastE2605.fastE2605Coeff1D 21837 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 21837 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_21837 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21837 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21837 (by decide)]
  exact coeff_21837
#print axioms elliptic_coeff_21837

theorem coeff_21841 : GPT6FastE2605.fastE2605Coeff1D 21841 = (-210:ℤ) := by decide +kernel
theorem elliptic_coeff_21841 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21841 = (-210:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21841 (by decide)]
  exact coeff_21841
#print axioms elliptic_coeff_21841

theorem coeff_21849 : GPT6FastE2605.fastE2605Coeff1D 21849 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 21849 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_21849 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21849 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21849 (by decide)]
  exact coeff_21849
#print axioms elliptic_coeff_21849

theorem coeff_21853 : GPT6FastE2605.fastE2605Coeff1D 21853 = (-354:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 13 1681
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 21853 =
    GPT6FastE2605.fastE2605Coeff1D 13 *
    GPT6FastE2605.fastE2605Coeff1D 1681 at h
  rw [h, GPT6Coeff1000.coeff_13, GPT6Coeff5000.coeff_1681]
  norm_num
theorem elliptic_coeff_21853 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21853 = (-354:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21853 (by decide)]
  exact coeff_21853
#print axioms elliptic_coeff_21853

theorem coeff_21857 : GPT6FastE2605.fastE2605Coeff1D 21857 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 21857 11
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_21857 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21857 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21857 (by decide)]
  exact coeff_21857
#print axioms elliptic_coeff_21857

theorem coeff_21861 : GPT6FastE2605.fastE2605Coeff1D 21861 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 21861 7
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_21861 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21861 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21861 (by decide)]
  exact coeff_21861
#print axioms elliptic_coeff_21861

theorem coeff_21869 : GPT6FastE2605.fastE2605Coeff1D 21869 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 21869 19
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_21869 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21869 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21869 (by decide)]
  exact coeff_21869
#print axioms elliptic_coeff_21869

theorem coeff_21873 : GPT6FastE2605.fastE2605Coeff1D 21873 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 21873 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_21873 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21873 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21873 (by decide)]
  exact coeff_21873
#print axioms elliptic_coeff_21873

theorem coeff_21877 : GPT6FastE2605.fastE2605Coeff1D 21877 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 21877 131
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_21877 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21877 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21877 (by decide)]
  exact coeff_21877
#print axioms elliptic_coeff_21877

theorem coeff_21881 : GPT6FastE2605.fastE2605Coeff1D 21881 = (218:ℤ) := by decide +kernel
theorem elliptic_coeff_21881 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21881 = (218:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21881 (by decide)]
  exact coeff_21881
#print axioms elliptic_coeff_21881

theorem coeff_21889 : GPT6FastE2605.fastE2605Coeff1D 21889 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 21889 7
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_21889 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21889 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21889 (by decide)]
  exact coeff_21889
#print axioms elliptic_coeff_21889

theorem coeff_21893 : GPT6FastE2605.fastE2605Coeff1D 21893 = (-286:ℤ) := by decide +kernel
theorem elliptic_coeff_21893 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21893 = (-286:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21893 (by decide)]
  exact coeff_21893
#print axioms elliptic_coeff_21893

theorem coeff_21897 : GPT6FastE2605.fastE2605Coeff1D 21897 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 21897 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_21897 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21897 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21897 (by decide)]
  exact coeff_21897
#print axioms elliptic_coeff_21897

theorem coeff_21901 : GPT6FastE2605.fastE2605Coeff1D 21901 = (-198:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 121 181
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 21901 =
    GPT6FastE2605.fastE2605Coeff1D 121 *
    GPT6FastE2605.fastE2605Coeff1D 181 at h
  rw [h, GPT6Coeff1000.coeff_121, GPT6Coeff1000.coeff_181]
  norm_num
theorem elliptic_coeff_21901 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21901 = (-198:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21901 (by decide)]
  exact coeff_21901
#print axioms elliptic_coeff_21901

theorem coeff_21909 : GPT6FastE2605.fastE2605Coeff1D 21909 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 21909 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_21909 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21909 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21909 (by decide)]
  exact coeff_21909
#print axioms elliptic_coeff_21909

theorem coeff_21913 : GPT6FastE2605.fastE2605Coeff1D 21913 = (140:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 17 1289
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 21913 =
    GPT6FastE2605.fastE2605Coeff1D 17 *
    GPT6FastE2605.fastE2605Coeff1D 1289 at h
  rw [h, GPT6Coeff1000.coeff_17, GPT6Coeff5000.coeff_1289]
  norm_num
theorem elliptic_coeff_21913 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21913 = (140:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21913 (by decide)]
  exact coeff_21913
#print axioms elliptic_coeff_21913

theorem coeff_21917 : GPT6FastE2605.fastE2605Coeff1D 21917 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 21917 7
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_21917 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21917 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21917 (by decide)]
  exact coeff_21917
#print axioms elliptic_coeff_21917

theorem coeff_21921 : GPT6FastE2605.fastE2605Coeff1D 21921 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 21921 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_21921 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21921 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21921 (by decide)]
  exact coeff_21921
#print axioms elliptic_coeff_21921

theorem coeff_21929 : GPT6FastE2605.fastE2605Coeff1D 21929 = (10:ℤ) := by decide +kernel
theorem elliptic_coeff_21929 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21929 = (10:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21929 (by decide)]
  exact coeff_21929
#print axioms elliptic_coeff_21929

theorem coeff_21933 : GPT6FastE2605.fastE2605Coeff1D 21933 = (-294:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 9 2437
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 21933 =
    GPT6FastE2605.fastE2605Coeff1D 9 *
    GPT6FastE2605.fastE2605Coeff1D 2437 at h
  rw [h, GPT6Coeff1000.coeff_9, GPT6Coeff5000.coeff_2437]
  norm_num
theorem elliptic_coeff_21933 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21933 = (-294:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21933 (by decide)]
  exact coeff_21933
#print axioms elliptic_coeff_21933

theorem coeff_21937 : GPT6FastE2605.fastE2605Coeff1D 21937 = (-162:ℤ) := by decide +kernel
theorem elliptic_coeff_21937 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21937 = (-162:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21937 (by decide)]
  exact coeff_21937
#print axioms elliptic_coeff_21937

theorem coeff_21941 : GPT6FastE2605.fastE2605Coeff1D 21941 = (92:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 37 593
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 21941 =
    GPT6FastE2605.fastE2605Coeff1D 37 *
    GPT6FastE2605.fastE2605Coeff1D 593 at h
  rw [h, GPT6Coeff1000.coeff_37, GPT6Coeff1000.coeff_593]
  norm_num
theorem elliptic_coeff_21941 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21941 = (92:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21941 (by decide)]
  exact coeff_21941
#print axioms elliptic_coeff_21941

theorem coeff_21949 : GPT6FastE2605.fastE2605Coeff1D 21949 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 21949 47
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_21949 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21949 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21949 (by decide)]
  exact coeff_21949
#print axioms elliptic_coeff_21949

theorem coeff_21953 : GPT6FastE2605.fastE2605Coeff1D 21953 = (-180:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 29 757
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 21953 =
    GPT6FastE2605.fastE2605Coeff1D 29 *
    GPT6FastE2605.fastE2605Coeff1D 757 at h
  rw [h, GPT6Coeff1000.coeff_29, GPT6Coeff1000.coeff_757]
  norm_num
theorem elliptic_coeff_21953 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21953 = (-180:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21953 (by decide)]
  exact coeff_21953
#print axioms elliptic_coeff_21953

end GPT6Coeff25000
