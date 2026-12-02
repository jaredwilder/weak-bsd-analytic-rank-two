import E2605FastOneDimAllCoefficients
import CMInertZero
import E2605FastMul
import Coeff1000Shard_000
import Coeff1000Shard_005
import Coeff5000Shard_007
import Coeff5000Shard_015
/-! Genuine E2605 coefficient batch 5001..25000; shard 149.
Candidate integer values from independent UNTRUSTED CSV, but each
single actual LFunction coefficient equality independently kernel checked
via the certified one-dimensional Gaussian integer evaluator.
NO native_decide, no external proof assumptions. -/
namespace GPT6Coeff25000
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem coeff_22917 : GPT6FastE2605.fastE2605Coeff1D 22917 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22917 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22917 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22917 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22917 (by decide)]
  exact coeff_22917
#print axioms elliptic_coeff_22917

theorem coeff_22921 : GPT6FastE2605.fastE2605Coeff1D 22921 = (278:ℤ) := by decide +kernel
theorem elliptic_coeff_22921 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22921 = (278:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22921 (by decide)]
  exact coeff_22921
#print axioms elliptic_coeff_22921

theorem coeff_22929 : GPT6FastE2605.fastE2605Coeff1D 22929 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22929 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22929 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22929 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22929 (by decide)]
  exact coeff_22929
#print axioms elliptic_coeff_22929

theorem coeff_22933 : GPT6FastE2605.fastE2605Coeff1D 22933 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22933 19
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22933 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22933 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22933 (by decide)]
  exact coeff_22933
#print axioms elliptic_coeff_22933

theorem coeff_22937 : GPT6FastE2605.fastE2605Coeff1D 22937 = (262:ℤ) := by decide +kernel
theorem elliptic_coeff_22937 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22937 = (262:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22937 (by decide)]
  exact coeff_22937
#print axioms elliptic_coeff_22937

theorem coeff_22941 : GPT6FastE2605.fastE2605Coeff1D 22941 = (42:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 9 2549
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 22941 =
    GPT6FastE2605.fastE2605Coeff1D 9 *
    GPT6FastE2605.fastE2605Coeff1D 2549 at h
  rw [h, GPT6Coeff1000.coeff_9, GPT6Coeff5000.coeff_2549]
  norm_num
theorem elliptic_coeff_22941 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22941 = (42:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22941 (by decide)]
  exact coeff_22941
#print axioms elliptic_coeff_22941

theorem coeff_22949 : GPT6FastE2605.fastE2605Coeff1D 22949 = (476:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 53 433
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 22949 =
    GPT6FastE2605.fastE2605Coeff1D 53 *
    GPT6FastE2605.fastE2605Coeff1D 433 at h
  rw [h, GPT6Coeff1000.coeff_53, GPT6Coeff1000.coeff_433]
  norm_num
theorem elliptic_coeff_22949 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22949 = (476:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22949 (by decide)]
  exact coeff_22949
#print axioms elliptic_coeff_22949

theorem coeff_22953 : GPT6FastE2605.fastE2605Coeff1D 22953 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22953 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22953 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22953 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22953 (by decide)]
  exact coeff_22953
#print axioms elliptic_coeff_22953

theorem coeff_22957 : GPT6FastE2605.fastE2605Coeff1D 22957 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22957 11
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22957 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22957 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22957 (by decide)]
  exact coeff_22957
#print axioms elliptic_coeff_22957

theorem coeff_22961 : GPT6FastE2605.fastE2605Coeff1D 22961 = (290:ℤ) := by decide +kernel
theorem elliptic_coeff_22961 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22961 = (290:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22961 (by decide)]
  exact coeff_22961
#print axioms elliptic_coeff_22961

theorem coeff_22969 : GPT6FastE2605.fastE2605Coeff1D 22969 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22969 103
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22969 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22969 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22969 (by decide)]
  exact coeff_22969
#print axioms elliptic_coeff_22969

theorem coeff_22973 : GPT6FastE2605.fastE2605Coeff1D 22973 = (106:ℤ) := by decide +kernel
theorem elliptic_coeff_22973 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22973 = (106:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22973 (by decide)]
  exact coeff_22973
#print axioms elliptic_coeff_22973

theorem coeff_22977 : GPT6FastE2605.fastE2605Coeff1D 22977 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22977 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22977 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22977 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22977 (by decide)]
  exact coeff_22977
#print axioms elliptic_coeff_22977

theorem coeff_22981 : GPT6FastE2605.fastE2605Coeff1D 22981 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22981 7
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22981 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22981 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22981 (by decide)]
  exact coeff_22981
#print axioms elliptic_coeff_22981

theorem coeff_22989 : GPT6FastE2605.fastE2605Coeff1D 22989 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 22989 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_22989 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22989 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22989 (by decide)]
  exact coeff_22989
#print axioms elliptic_coeff_22989

theorem coeff_22993 : GPT6FastE2605.fastE2605Coeff1D 22993 = (-66:ℤ) := by decide +kernel
theorem elliptic_coeff_22993 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22993 = (-66:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22993 (by decide)]
  exact coeff_22993
#print axioms elliptic_coeff_22993

theorem coeff_22997 : GPT6FastE2605.fastE2605Coeff1D 22997 = (600:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 13 1769
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 22997 =
    GPT6FastE2605.fastE2605Coeff1D 13 *
    GPT6FastE2605.fastE2605Coeff1D 1769 at h
  rw [h, GPT6Coeff1000.coeff_13, GPT6Coeff5000.coeff_1769]
  norm_num
theorem elliptic_coeff_22997 : (FearlessSquarefreeAnalytic.W 2605).LFunction 22997 = (600:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 22997 (by decide)]
  exact coeff_22997
#print axioms elliptic_coeff_22997

theorem coeff_23001 : GPT6FastE2605.fastE2605Coeff1D 23001 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23001 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23001 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23001 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23001 (by decide)]
  exact coeff_23001
#print axioms elliptic_coeff_23001

theorem coeff_23009 : GPT6FastE2605.fastE2605Coeff1D 23009 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23009 7
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23009 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23009 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23009 (by decide)]
  exact coeff_23009
#print axioms elliptic_coeff_23009

theorem coeff_23013 : GPT6FastE2605.fastE2605Coeff1D 23013 = (126:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 9 2557
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 23013 =
    GPT6FastE2605.fastE2605Coeff1D 9 *
    GPT6FastE2605.fastE2605Coeff1D 2557 at h
  rw [h, GPT6Coeff1000.coeff_9, GPT6Coeff5000.coeff_2557]
  norm_num
theorem elliptic_coeff_23013 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23013 = (126:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23013 (by decide)]
  exact coeff_23013
#print axioms elliptic_coeff_23013

theorem coeff_23017 : GPT6FastE2605.fastE2605Coeff1D 23017 = (282:ℤ) := by decide +kernel
theorem elliptic_coeff_23017 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23017 = (282:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23017 (by decide)]
  exact coeff_23017
#print axioms elliptic_coeff_23017

theorem coeff_23021 : GPT6FastE2605.fastE2605Coeff1D 23021 = (-250:ℤ) := by decide +kernel
theorem elliptic_coeff_23021 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23021 = (-250:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23021 (by decide)]
  exact coeff_23021
#print axioms elliptic_coeff_23021

theorem coeff_23029 : GPT6FastE2605.fastE2605Coeff1D 23029 = (46:ℤ) := by decide +kernel
theorem elliptic_coeff_23029 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23029 = (46:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23029 (by decide)]
  exact coeff_23029
#print axioms elliptic_coeff_23029

theorem coeff_23033 : GPT6FastE2605.fastE2605Coeff1D 23033 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23033 31
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23033 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23033 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23033 (by decide)]
  exact coeff_23033
#print axioms elliptic_coeff_23033

end GPT6Coeff25000
