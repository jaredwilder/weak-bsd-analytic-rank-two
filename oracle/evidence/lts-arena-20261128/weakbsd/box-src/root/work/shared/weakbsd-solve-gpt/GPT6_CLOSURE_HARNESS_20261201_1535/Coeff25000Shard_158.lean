import E2605FastOneDimAllCoefficients
import CMInertZero
import E2605FastMul
import Coeff1000Shard_000
import Coeff1000Shard_010
import Coeff5000Shard_008
import Coeff5000Shard_016
/-! Genuine E2605 coefficient batch 5001..25000; shard 158.
Candidate integer values from independent UNTRUSTED CSV, but each
single actual LFunction coefficient equality independently kernel checked
via the certified one-dimensional Gaussian integer evaluator.
NO native_decide, no external proof assumptions. -/
namespace GPT6Coeff25000
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem coeff_23997 : GPT6FastE2605.fastE2605Coeff1D 23997 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23997 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23997 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23997 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23997 (by decide)]
  exact coeff_23997
#print axioms elliptic_coeff_23997

theorem coeff_24001 : GPT6FastE2605.fastE2605Coeff1D 24001 = (270:ℤ) := by decide +kernel
theorem elliptic_coeff_24001 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24001 = (270:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24001 (by decide)]
  exact coeff_24001
#print axioms elliptic_coeff_24001

theorem coeff_24009 : GPT6FastE2605.fastE2605Coeff1D 24009 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24009 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24009 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24009 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24009 (by decide)]
  exact coeff_24009
#print axioms elliptic_coeff_24009

theorem coeff_24013 : GPT6FastE2605.fastE2605Coeff1D 24013 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24013 11
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24013 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24013 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24013 (by decide)]
  exact coeff_24013
#print axioms elliptic_coeff_24013

theorem coeff_24017 : GPT6FastE2605.fastE2605Coeff1D 24017 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24017 7
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24017 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24017 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24017 (by decide)]
  exact coeff_24017
#print axioms elliptic_coeff_24017

theorem coeff_24021 : GPT6FastE2605.fastE2605Coeff1D 24021 = (-132:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 9 2669
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 24021 =
    GPT6FastE2605.fastE2605Coeff1D 9 *
    GPT6FastE2605.fastE2605Coeff1D 2669 at h
  rw [h, GPT6Coeff1000.coeff_9, GPT6Coeff5000.coeff_2669]
  norm_num
theorem elliptic_coeff_24021 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24021 = (-132:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24021 (by decide)]
  exact coeff_24021
#print axioms elliptic_coeff_24021

theorem coeff_24029 : GPT6FastE2605.fastE2605Coeff1D 24029 = (-310:ℤ) := by decide +kernel
theorem elliptic_coeff_24029 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24029 = (-310:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24029 (by decide)]
  exact coeff_24029
#print axioms elliptic_coeff_24029

theorem coeff_24033 : GPT6FastE2605.fastE2605Coeff1D 24033 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24033 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24033 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24033 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24033 (by decide)]
  exact coeff_24033
#print axioms elliptic_coeff_24033

theorem coeff_24037 : GPT6FastE2605.fastE2605Coeff1D 24037 = (258:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 13 1849
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 24037 =
    GPT6FastE2605.fastE2605Coeff1D 13 *
    GPT6FastE2605.fastE2605Coeff1D 1849 at h
  rw [h, GPT6Coeff1000.coeff_13, GPT6Coeff5000.coeff_1849]
  norm_num
theorem elliptic_coeff_24037 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24037 = (258:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24037 (by decide)]
  exact coeff_24037
#print axioms elliptic_coeff_24037

theorem coeff_24041 : GPT6FastE2605.fastE2605Coeff1D 24041 = (540:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 29 829
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 24041 =
    GPT6FastE2605.fastE2605Coeff1D 29 *
    GPT6FastE2605.fastE2605Coeff1D 829 at h
  rw [h, GPT6Coeff1000.coeff_29, GPT6Coeff1000.coeff_829]
  norm_num
theorem elliptic_coeff_24041 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24041 = (540:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24041 (by decide)]
  exact coeff_24041
#print axioms elliptic_coeff_24041

theorem coeff_24049 : GPT6FastE2605.fastE2605Coeff1D 24049 = (-286:ℤ) := by decide +kernel
theorem elliptic_coeff_24049 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24049 = (-286:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24049 (by decide)]
  exact coeff_24049
#print axioms elliptic_coeff_24049

theorem coeff_24053 : GPT6FastE2605.fastE2605Coeff1D 24053 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24053 67
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24053 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24053 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24053 (by decide)]
  exact coeff_24053
#print axioms elliptic_coeff_24053

theorem coeff_24057 : GPT6FastE2605.fastE2605Coeff1D 24057 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24057 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24057 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24057 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24057 (by decide)]
  exact coeff_24057
#print axioms elliptic_coeff_24057

theorem coeff_24061 : GPT6FastE2605.fastE2605Coeff1D 24061 = (-310:ℤ) := by decide +kernel
theorem elliptic_coeff_24061 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24061 = (-310:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24061 (by decide)]
  exact coeff_24061
#print axioms elliptic_coeff_24061

theorem coeff_24069 : GPT6FastE2605.fastE2605Coeff1D 24069 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24069 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24069 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24069 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24069 (by decide)]
  exact coeff_24069
#print axioms elliptic_coeff_24069

theorem coeff_24073 : GPT6FastE2605.fastE2605Coeff1D 24073 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24073 7
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24073 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24073 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24073 (by decide)]
  exact coeff_24073
#print axioms elliptic_coeff_24073

theorem coeff_24077 : GPT6FastE2605.fastE2605Coeff1D 24077 = (38:ℤ) := by decide +kernel
theorem elliptic_coeff_24077 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24077 = (38:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24077 (by decide)]
  exact coeff_24077
#print axioms elliptic_coeff_24077

theorem coeff_24081 : GPT6FastE2605.fastE2605Coeff1D 24081 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24081 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24081 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24081 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24081 (by decide)]
  exact coeff_24081
#print axioms elliptic_coeff_24081

theorem coeff_24089 : GPT6FastE2605.fastE2605Coeff1D 24089 = (72:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 13 1853
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 24089 =
    GPT6FastE2605.fastE2605Coeff1D 13 *
    GPT6FastE2605.fastE2605Coeff1D 1853 at h
  rw [h, GPT6Coeff1000.coeff_13, GPT6Coeff5000.coeff_1853]
  norm_num
theorem elliptic_coeff_24089 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24089 = (72:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24089 (by decide)]
  exact coeff_24089
#print axioms elliptic_coeff_24089

theorem coeff_24093 : GPT6FastE2605.fastE2605Coeff1D 24093 = (234:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 9 2677
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 24093 =
    GPT6FastE2605.fastE2605Coeff1D 9 *
    GPT6FastE2605.fastE2605Coeff1D 2677 at h
  rw [h, GPT6Coeff1000.coeff_9, GPT6Coeff5000.coeff_2677]
  norm_num
theorem elliptic_coeff_24093 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24093 = (234:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24093 (by decide)]
  exact coeff_24093
#print axioms elliptic_coeff_24093

theorem coeff_24097 : GPT6FastE2605.fastE2605Coeff1D 24097 = (-302:ℤ) := by decide +kernel
theorem elliptic_coeff_24097 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24097 = (-302:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24097 (by decide)]
  exact coeff_24097
#print axioms elliptic_coeff_24097

theorem coeff_24101 : GPT6FastE2605.fastE2605Coeff1D 24101 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24101 7
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24101 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24101 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24101 (by decide)]
  exact coeff_24101
#print axioms elliptic_coeff_24101

theorem coeff_24109 : GPT6FastE2605.fastE2605Coeff1D 24109 = (294:ℤ) := by decide +kernel
theorem elliptic_coeff_24109 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24109 = (294:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24109 (by decide)]
  exact coeff_24109
#print axioms elliptic_coeff_24109

theorem coeff_24113 : GPT6FastE2605.fastE2605Coeff1D 24113 = (-94:ℤ) := by decide +kernel
theorem elliptic_coeff_24113 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24113 = (-94:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24113 (by decide)]
  exact coeff_24113
#print axioms elliptic_coeff_24113

end GPT6Coeff25000
