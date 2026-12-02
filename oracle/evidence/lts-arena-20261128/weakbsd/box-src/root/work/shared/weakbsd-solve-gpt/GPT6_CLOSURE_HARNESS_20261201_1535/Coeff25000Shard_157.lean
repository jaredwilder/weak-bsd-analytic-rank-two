import E2605FastOneDimAllCoefficients
import CMInertZero
import E2605FastMul
import Coeff1000Shard_000
import Coeff1000Shard_001
import Coeff1000Shard_003
import Coeff5000Shard_004
import Coeff5000Shard_016
/-! Genuine E2605 coefficient batch 5001..25000; shard 157.
Candidate integer values from independent UNTRUSTED CSV, but each
single actual LFunction coefficient equality independently kernel checked
via the certified one-dimensional Gaussian integer evaluator.
NO native_decide, no external proof assumptions. -/
namespace GPT6Coeff25000
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem coeff_23877 : GPT6FastE2605.fastE2605Coeff1D 23877 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23877 7
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23877 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23877 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23877 (by decide)]
  exact coeff_23877
#print axioms elliptic_coeff_23877

theorem coeff_23881 : GPT6FastE2605.fastE2605Coeff1D 23881 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23881 11
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23881 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23881 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23881 (by decide)]
  exact coeff_23881
#print axioms elliptic_coeff_23881

theorem coeff_23889 : GPT6FastE2605.fastE2605Coeff1D 23889 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23889 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23889 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23889 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23889 (by decide)]
  exact coeff_23889
#print axioms elliptic_coeff_23889

theorem coeff_23893 : GPT6FastE2605.fastE2605Coeff1D 23893 = (-306:ℤ) := by decide +kernel
theorem elliptic_coeff_23893 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23893 = (-306:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23893 (by decide)]
  exact coeff_23893
#print axioms elliptic_coeff_23893

theorem coeff_23897 : GPT6FastE2605.fastE2605Coeff1D 23897 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23897 23
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23897 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23897 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23897 (by decide)]
  exact coeff_23897
#print axioms elliptic_coeff_23897

theorem coeff_23901 : GPT6FastE2605.fastE2605Coeff1D 23901 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23901 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23901 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23901 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23901 (by decide)]
  exact coeff_23901
#print axioms elliptic_coeff_23901

theorem coeff_23909 : GPT6FastE2605.fastE2605Coeff1D 23909 = (190:ℤ) := by decide +kernel
theorem elliptic_coeff_23909 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23909 = (190:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23909 (by decide)]
  exact coeff_23909
#print axioms elliptic_coeff_23909

theorem coeff_23913 : GPT6FastE2605.fastE2605Coeff1D 23913 = (294:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 9 2657
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 23913 =
    GPT6FastE2605.fastE2605Coeff1D 9 *
    GPT6FastE2605.fastE2605Coeff1D 2657 at h
  rw [h, GPT6Coeff1000.coeff_9, GPT6Coeff5000.coeff_2657]
  norm_num
theorem elliptic_coeff_23913 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23913 = (294:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23913 (by decide)]
  exact coeff_23913
#print axioms elliptic_coeff_23913

theorem coeff_23917 : GPT6FastE2605.fastE2605Coeff1D 23917 = (-102:ℤ) := by decide +kernel
theorem elliptic_coeff_23917 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23917 = (-102:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23917 (by decide)]
  exact coeff_23917
#print axioms elliptic_coeff_23917

theorem coeff_23921 : GPT6FastE2605.fastE2605Coeff1D 23921 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23921 19
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23921 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23921 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23921 (by decide)]
  exact coeff_23921
#print axioms elliptic_coeff_23921

theorem coeff_23929 : GPT6FastE2605.fastE2605Coeff1D 23929 = (90:ℤ) := by decide +kernel
theorem elliptic_coeff_23929 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23929 = (90:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23929 (by decide)]
  exact coeff_23929
#print axioms elliptic_coeff_23929

theorem coeff_23933 : GPT6FastE2605.fastE2605Coeff1D 23933 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23933 7
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23933 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23933 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23933 (by decide)]
  exact coeff_23933
#print axioms elliptic_coeff_23933

theorem coeff_23937 : GPT6FastE2605.fastE2605Coeff1D 23937 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23937 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23937 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23937 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23937 (by decide)]
  exact coeff_23937
#print axioms elliptic_coeff_23937

theorem coeff_23941 : GPT6FastE2605.fastE2605Coeff1D 23941 = (-260:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 89 269
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 23941 =
    GPT6FastE2605.fastE2605Coeff1D 89 *
    GPT6FastE2605.fastE2605Coeff1D 269 at h
  rw [h, GPT6Coeff1000.coeff_89, GPT6Coeff1000.coeff_269]
  norm_num
theorem elliptic_coeff_23941 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23941 = (-260:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23941 (by decide)]
  exact coeff_23941
#print axioms elliptic_coeff_23941

theorem coeff_23949 : GPT6FastE2605.fastE2605Coeff1D 23949 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23949 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23949 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23949 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23949 (by decide)]
  exact coeff_23949
#print axioms elliptic_coeff_23949

theorem coeff_23953 : GPT6FastE2605.fastE2605Coeff1D 23953 = (-100:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 17 1409
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 23953 =
    GPT6FastE2605.fastE2605Coeff1D 17 *
    GPT6FastE2605.fastE2605Coeff1D 1409 at h
  rw [h, GPT6Coeff1000.coeff_17, GPT6Coeff5000.coeff_1409]
  norm_num
theorem elliptic_coeff_23953 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23953 = (-100:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23953 (by decide)]
  exact coeff_23953
#print axioms elliptic_coeff_23953

theorem coeff_23957 : GPT6FastE2605.fastE2605Coeff1D 23957 = (-302:ℤ) := by decide +kernel
theorem elliptic_coeff_23957 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23957 = (-302:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23957 (by decide)]
  exact coeff_23957
#print axioms elliptic_coeff_23957

theorem coeff_23961 : GPT6FastE2605.fastE2605Coeff1D 23961 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23961 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23961 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23961 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23961 (by decide)]
  exact coeff_23961
#print axioms elliptic_coeff_23961

theorem coeff_23969 : GPT6FastE2605.fastE2605Coeff1D 23969 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23969 11
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23969 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23969 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23969 (by decide)]
  exact coeff_23969
#print axioms elliptic_coeff_23969

theorem coeff_23973 : GPT6FastE2605.fastE2605Coeff1D 23973 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23973 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23973 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23973 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23973 (by decide)]
  exact coeff_23973
#print axioms elliptic_coeff_23973

theorem coeff_23977 : GPT6FastE2605.fastE2605Coeff1D 23977 = (-282:ℤ) := by decide +kernel
theorem elliptic_coeff_23977 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23977 = (-282:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23977 (by decide)]
  exact coeff_23977
#print axioms elliptic_coeff_23977

theorem coeff_23981 : GPT6FastE2605.fastE2605Coeff1D 23981 = (218:ℤ) := by decide +kernel
theorem elliptic_coeff_23981 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23981 = (218:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23981 (by decide)]
  exact coeff_23981
#print axioms elliptic_coeff_23981

theorem coeff_23989 : GPT6FastE2605.fastE2605Coeff1D 23989 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23989 7
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23989 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23989 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23989 (by decide)]
  exact coeff_23989
#print axioms elliptic_coeff_23989

theorem coeff_23993 : GPT6FastE2605.fastE2605Coeff1D 23993 = (-214:ℤ) := by decide +kernel
theorem elliptic_coeff_23993 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23993 = (-214:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23993 (by decide)]
  exact coeff_23993
#print axioms elliptic_coeff_23993

end GPT6Coeff25000
