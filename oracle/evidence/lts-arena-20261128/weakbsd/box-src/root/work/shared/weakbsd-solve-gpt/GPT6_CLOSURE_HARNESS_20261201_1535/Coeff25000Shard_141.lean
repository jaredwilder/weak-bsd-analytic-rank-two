import E2605FastOneDimAllCoefficients
import CMInertZero
import E2605FastMul
import Coeff1000Shard_000
import Coeff1000Shard_004
import Coeff1000Shard_005
import Coeff1000Shard_009
import Coeff5000Shard_002
import Coeff5000Shard_006
import Coeff5000Shard_014
/-! Genuine E2605 coefficient batch 5001..25000; shard 141.
Candidate integer values from independent UNTRUSTED CSV, but each
single actual LFunction coefficient equality independently kernel checked
via the certified one-dimensional Gaussian integer evaluator.
NO native_decide, no external proof assumptions. -/
namespace GPT6Coeff25000
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem coeff_21957 : GPT6FastE2605.fastE2605Coeff1D 21957 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 21957 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_21957 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21957 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21957 (by decide)]
  exact coeff_21957
#print axioms elliptic_coeff_21957

theorem coeff_21961 : GPT6FastE2605.fastE2605Coeff1D 21961 = (70:ℤ) := by decide +kernel
theorem elliptic_coeff_21961 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21961 = (70:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21961 (by decide)]
  exact coeff_21961
#print axioms elliptic_coeff_21961

theorem coeff_21969 : GPT6FastE2605.fastE2605Coeff1D 21969 = (174:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 9 2441
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 21969 =
    GPT6FastE2605.fastE2605Coeff1D 9 *
    GPT6FastE2605.fastE2605Coeff1D 2441 at h
  rw [h, GPT6Coeff1000.coeff_9, GPT6Coeff5000.coeff_2441]
  norm_num
theorem elliptic_coeff_21969 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21969 = (174:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21969 (by decide)]
  exact coeff_21969
#print axioms elliptic_coeff_21969

theorem coeff_21973 : GPT6FastE2605.fastE2605Coeff1D 21973 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 21973 7
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_21973 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21973 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21973 (by decide)]
  exact coeff_21973
#print axioms elliptic_coeff_21973

theorem coeff_21977 : GPT6FastE2605.fastE2605Coeff1D 21977 = (-118:ℤ) := by decide +kernel
theorem elliptic_coeff_21977 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21977 = (-118:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21977 (by decide)]
  exact coeff_21977
#print axioms elliptic_coeff_21977

theorem coeff_21981 : GPT6FastE2605.fastE2605Coeff1D 21981 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 21981 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_21981 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21981 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21981 (by decide)]
  exact coeff_21981
#print axioms elliptic_coeff_21981

theorem coeff_21989 : GPT6FastE2605.fastE2605Coeff1D 21989 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 21989 11
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_21989 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21989 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21989 (by decide)]
  exact coeff_21989
#print axioms elliptic_coeff_21989

theorem coeff_21993 : GPT6FastE2605.fastE2605Coeff1D 21993 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 21993 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_21993 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21993 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21993 (by decide)]
  exact coeff_21993
#print axioms elliptic_coeff_21993

theorem coeff_21997 : GPT6FastE2605.fastE2605Coeff1D 21997 = (-282:ℤ) := by decide +kernel
theorem elliptic_coeff_21997 : (FearlessSquarefreeAnalytic.W 2605).LFunction 21997 = (-282:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 21997 (by decide)]
  exact coeff_21997
#print axioms elliptic_coeff_21997

theorem coeff_22001 : GPT6FastE2605.fastE2605Coeff1D 22001 = (98:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 49 449
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 22001 =
    GPT6FastE2605.fastE2605Coeff1D 49 *
    GPT6FastE2605.fastE2605Coeff1D 449 at h
  rw [h, GPT6Coeff1000.coeff_49, GPT6Coeff1000.coeff_449]
  norm_num
theorem elliptic_coeff_22001 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22001 = (98:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22001 (by decide)]
  exact coeff_22001
#print axioms elliptic_coeff_22001

theorem coeff_22009 : GPT6FastE2605.fastE2605Coeff1D 22009 = (-444:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 13 1693
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 22009 =
    GPT6FastE2605.fastE2605Coeff1D 13 *
    GPT6FastE2605.fastE2605Coeff1D 1693 at h
  rw [h, GPT6Coeff1000.coeff_13, GPT6Coeff5000.coeff_1693]
  norm_num
theorem elliptic_coeff_22009 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22009 = (-444:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22009 (by decide)]
  exact coeff_22009
#print axioms elliptic_coeff_22009

theorem coeff_22013 : GPT6FastE2605.fastE2605Coeff1D 22013 = (86:ℤ) := by decide +kernel
theorem elliptic_coeff_22013 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22013 = (86:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22013 (by decide)]
  exact coeff_22013
#print axioms elliptic_coeff_22013

theorem coeff_22017 : GPT6FastE2605.fastE2605Coeff1D 22017 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22017 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22017 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22017 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22017 (by decide)]
  exact coeff_22017
#print axioms elliptic_coeff_22017

theorem coeff_22021 : GPT6FastE2605.fastE2605Coeff1D 22021 = (-190:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 61 361
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 22021 =
    GPT6FastE2605.fastE2605Coeff1D 61 *
    GPT6FastE2605.fastE2605Coeff1D 361 at h
  rw [h, GPT6Coeff1000.coeff_61, GPT6Coeff1000.coeff_361]
  norm_num
theorem elliptic_coeff_22021 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22021 = (-190:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22021 (by decide)]
  exact coeff_22021
#print axioms elliptic_coeff_22021

theorem coeff_22029 : GPT6FastE2605.fastE2605Coeff1D 22029 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22029 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22029 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22029 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22029 (by decide)]
  exact coeff_22029
#print axioms elliptic_coeff_22029

theorem coeff_22033 : GPT6FastE2605.fastE2605Coeff1D 22033 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22033 11
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22033 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22033 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22033 (by decide)]
  exact coeff_22033
#print axioms elliptic_coeff_22033

theorem coeff_22037 : GPT6FastE2605.fastE2605Coeff1D 22037 = (242:ℤ) := by decide +kernel
theorem elliptic_coeff_22037 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22037 = (242:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22037 (by decide)]
  exact coeff_22037
#print axioms elliptic_coeff_22037

theorem coeff_22041 : GPT6FastE2605.fastE2605Coeff1D 22041 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22041 31
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22041 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22041 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22041 (by decide)]
  exact coeff_22041
#print axioms elliptic_coeff_22041

theorem coeff_22049 : GPT6FastE2605.fastE2605Coeff1D 22049 = (-4:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 17 1297
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 22049 =
    GPT6FastE2605.fastE2605Coeff1D 17 *
    GPT6FastE2605.fastE2605Coeff1D 1297 at h
  rw [h, GPT6Coeff1000.coeff_17, GPT6Coeff5000.coeff_1297]
  norm_num
theorem elliptic_coeff_22049 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22049 = (-4:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22049 (by decide)]
  exact coeff_22049
#print axioms elliptic_coeff_22049

theorem coeff_22053 : GPT6FastE2605.fastE2605Coeff1D 22053 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22053 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22053 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22053 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22053 (by decide)]
  exact coeff_22053
#print axioms elliptic_coeff_22053

theorem coeff_22057 : GPT6FastE2605.fastE2605Coeff1D 22057 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22057 7
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22057 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22057 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22057 (by decide)]
  exact coeff_22057
#print axioms elliptic_coeff_22057

theorem coeff_22061 : GPT6FastE2605.fastE2605Coeff1D 22061 = (-492:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 13 1697
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 22061 =
    GPT6FastE2605.fastE2605Coeff1D 13 *
    GPT6FastE2605.fastE2605Coeff1D 1697 at h
  rw [h, GPT6Coeff1000.coeff_13, GPT6Coeff5000.coeff_1697]
  norm_num
theorem elliptic_coeff_22061 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22061 = (-492:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22061 (by decide)]
  exact coeff_22061
#print axioms elliptic_coeff_22061

theorem coeff_22069 : GPT6FastE2605.fastE2605Coeff1D 22069 = (-380:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 29 761
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 22069 =
    GPT6FastE2605.fastE2605Coeff1D 29 *
    GPT6FastE2605.fastE2605Coeff1D 761 at h
  rw [h, GPT6Coeff1000.coeff_29, GPT6Coeff1000.coeff_761]
  norm_num
theorem elliptic_coeff_22069 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22069 = (-380:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22069 (by decide)]
  exact coeff_22069
#print axioms elliptic_coeff_22069

theorem coeff_22073 : GPT6FastE2605.fastE2605Coeff1D 22073 = (26:ℤ) := by decide +kernel
theorem elliptic_coeff_22073 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22073 = (26:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22073 (by decide)]
  exact coeff_22073
#print axioms elliptic_coeff_22073

end GPT6Coeff25000
