import E2605FastOneDimAllCoefficients
import CMInertZero
import E2605FastMul
import Coeff1000Shard_000
import Coeff1000Shard_001
import Coeff1000Shard_002
import Coeff1000Shard_003
import Coeff1000Shard_009
import Coeff5000Shard_003
import Coeff5000Shard_007
import Coeff5000Shard_015
/-! Genuine E2605 coefficient batch 5001..25000; shard 150.
Candidate integer values from independent UNTRUSTED CSV, but each
single actual LFunction coefficient equality independently kernel checked
via the certified one-dimensional Gaussian integer evaluator.
NO native_decide, no external proof assumptions. -/
namespace GPT6Coeff25000
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem coeff_23037 : GPT6FastE2605.fastE2605Coeff1D 23037 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23037 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23037 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23037 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23037 (by decide)]
  exact coeff_23037
#print axioms elliptic_coeff_23037

theorem coeff_23041 : GPT6FastE2605.fastE2605Coeff1D 23041 = (258:ℤ) := by decide +kernel
theorem elliptic_coeff_23041 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23041 = (258:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23041 (by decide)]
  exact coeff_23041
#print axioms elliptic_coeff_23041

theorem coeff_23049 : GPT6FastE2605.fastE2605Coeff1D 23049 = (36:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 9 2561
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 23049 =
    GPT6FastE2605.fastE2605Coeff1D 9 *
    GPT6FastE2605.fastE2605Coeff1D 2561 at h
  rw [h, GPT6Coeff1000.coeff_9, GPT6Coeff5000.coeff_2561]
  norm_num
theorem elliptic_coeff_23049 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23049 = (36:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23049 (by decide)]
  exact coeff_23049
#print axioms elliptic_coeff_23049

theorem coeff_23053 : GPT6FastE2605.fastE2605Coeff1D 23053 = (-294:ℤ) := by decide +kernel
theorem elliptic_coeff_23053 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23053 = (-294:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23053 (by decide)]
  exact coeff_23053
#print axioms elliptic_coeff_23053

theorem coeff_23057 : GPT6FastE2605.fastE2605Coeff1D 23057 = (302:ℤ) := by decide +kernel
theorem elliptic_coeff_23057 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23057 = (302:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23057 (by decide)]
  exact coeff_23057
#print axioms elliptic_coeff_23057

theorem coeff_23061 : GPT6FastE2605.fastE2605Coeff1D 23061 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23061 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23061 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23061 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23061 (by decide)]
  exact coeff_23061
#print axioms elliptic_coeff_23061

theorem coeff_23069 : GPT6FastE2605.fastE2605Coeff1D 23069 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23069 23
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23069 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23069 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23069 (by decide)]
  exact coeff_23069
#print axioms elliptic_coeff_23069

theorem coeff_23073 : GPT6FastE2605.fastE2605Coeff1D 23073 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23073 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23073 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23073 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23073 (by decide)]
  exact coeff_23073
#print axioms elliptic_coeff_23073

theorem coeff_23077 : GPT6FastE2605.fastE2605Coeff1D 23077 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23077 47
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23077 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23077 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23077 (by decide)]
  exact coeff_23077
#print axioms elliptic_coeff_23077

theorem coeff_23081 : GPT6FastE2605.fastE2605Coeff1D 23081 = (118:ℤ) := by decide +kernel
theorem elliptic_coeff_23081 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23081 = (118:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23081 (by decide)]
  exact coeff_23081
#print axioms elliptic_coeff_23081

theorem coeff_23089 : GPT6FastE2605.fastE2605Coeff1D 23089 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23089 11
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23089 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23089 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23089 (by decide)]
  exact coeff_23089
#print axioms elliptic_coeff_23089

theorem coeff_23093 : GPT6FastE2605.fastE2605Coeff1D 23093 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23093 7
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23093 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23093 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23093 (by decide)]
  exact coeff_23093
#print axioms elliptic_coeff_23093

theorem coeff_23097 : GPT6FastE2605.fastE2605Coeff1D 23097 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23097 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23097 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23097 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23097 (by decide)]
  exact coeff_23097
#print axioms elliptic_coeff_23097

theorem coeff_23101 : GPT6FastE2605.fastE2605Coeff1D 23101 = (468:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 13 1777
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 23101 =
    GPT6FastE2605.fastE2605Coeff1D 13 *
    GPT6FastE2605.fastE2605Coeff1D 1777 at h
  rw [h, GPT6Coeff1000.coeff_13, GPT6Coeff5000.coeff_1777]
  norm_num
theorem elliptic_coeff_23101 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23101 = (468:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23101 (by decide)]
  exact coeff_23101
#print axioms elliptic_coeff_23101

theorem coeff_23109 : GPT6FastE2605.fastE2605Coeff1D 23109 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23109 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23109 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23109 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23109 (by decide)]
  exact coeff_23109
#print axioms elliptic_coeff_23109

theorem coeff_23113 : GPT6FastE2605.fastE2605Coeff1D 23113 = (220:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 29 797
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 23113 =
    GPT6FastE2605.fastE2605Coeff1D 29 *
    GPT6FastE2605.fastE2605Coeff1D 797 at h
  rw [h, GPT6Coeff1000.coeff_29, GPT6Coeff1000.coeff_797]
  norm_num
theorem elliptic_coeff_23113 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23113 = (220:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23113 (by decide)]
  exact coeff_23113
#print axioms elliptic_coeff_23113

theorem coeff_23117 : GPT6FastE2605.fastE2605Coeff1D 23117 = (-218:ℤ) := by decide +kernel
theorem elliptic_coeff_23117 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23117 = (-218:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23117 (by decide)]
  exact coeff_23117
#print axioms elliptic_coeff_23117

theorem coeff_23121 : GPT6FastE2605.fastE2605Coeff1D 23121 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23121 7
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23121 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23121 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23121 (by decide)]
  exact coeff_23121
#print axioms elliptic_coeff_23121

theorem coeff_23129 : GPT6FastE2605.fastE2605Coeff1D 23129 = (60:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 101 229
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 23129 =
    GPT6FastE2605.fastE2605Coeff1D 101 *
    GPT6FastE2605.fastE2605Coeff1D 229 at h
  rw [h, GPT6Coeff1000.coeff_101, GPT6Coeff1000.coeff_229]
  norm_num
theorem elliptic_coeff_23129 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23129 = (60:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23129 (by decide)]
  exact coeff_23129
#print axioms elliptic_coeff_23129

theorem coeff_23133 : GPT6FastE2605.fastE2605Coeff1D 23133 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23133 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23133 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23133 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23133 (by decide)]
  exact coeff_23133
#print axioms elliptic_coeff_23133

theorem coeff_23137 : GPT6FastE2605.fastE2605Coeff1D 23137 = (-124:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 17 1361
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 23137 =
    GPT6FastE2605.fastE2605Coeff1D 17 *
    GPT6FastE2605.fastE2605Coeff1D 1361 at h
  rw [h, GPT6Coeff1000.coeff_17, GPT6Coeff5000.coeff_1361]
  norm_num
theorem elliptic_coeff_23137 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23137 = (-124:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23137 (by decide)]
  exact coeff_23137
#print axioms elliptic_coeff_23137

theorem coeff_23141 : GPT6FastE2605.fastE2605Coeff1D 23141 = (132:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 73 317
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 23141 =
    GPT6FastE2605.fastE2605Coeff1D 73 *
    GPT6FastE2605.fastE2605Coeff1D 317 at h
  rw [h, GPT6Coeff1000.coeff_73, GPT6Coeff1000.coeff_317]
  norm_num
theorem elliptic_coeff_23141 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23141 = (132:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23141 (by decide)]
  exact coeff_23141
#print axioms elliptic_coeff_23141

theorem coeff_23149 : GPT6FastE2605.fastE2605Coeff1D 23149 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23149 7
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23149 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23149 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23149 (by decide)]
  exact coeff_23149
#print axioms elliptic_coeff_23149

theorem coeff_23153 : GPT6FastE2605.fastE2605Coeff1D 23153 = (-506:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 137 169
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 23153 =
    GPT6FastE2605.fastE2605Coeff1D 137 *
    GPT6FastE2605.fastE2605Coeff1D 169 at h
  rw [h, GPT6Coeff1000.coeff_137, GPT6Coeff1000.coeff_169]
  norm_num
theorem elliptic_coeff_23153 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23153 = (-506:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23153 (by decide)]
  exact coeff_23153
#print axioms elliptic_coeff_23153

end GPT6Coeff25000
