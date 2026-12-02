import E2605FastOneDimAllCoefficients
import CMInertZero
import E2605FastMul
import Coeff1000Shard_000
import Coeff1000Shard_001
import Coeff1000Shard_002
import Coeff5000Shard_009
import Coeff5000Shard_017
/-! Genuine E2605 coefficient batch 5001..25000; shard 166.
Candidate integer values from independent UNTRUSTED CSV, but each
single actual LFunction coefficient equality independently kernel checked
via the certified one-dimensional Gaussian integer evaluator.
NO native_decide, no external proof assumptions. -/
namespace GPT6Coeff25000
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem coeff_24957 : GPT6FastE2605.fastE2605Coeff1D 24957 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24957 47
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24957 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24957 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24957 (by decide)]
  exact coeff_24957
#print axioms elliptic_coeff_24957

theorem coeff_24961 : GPT6FastE2605.fastE2605Coeff1D 24961 = (180:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 109 229
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 24961 =
    GPT6FastE2605.fastE2605Coeff1D 109 *
    GPT6FastE2605.fastE2605Coeff1D 229 at h
  rw [h, GPT6Coeff1000.coeff_109, GPT6Coeff1000.coeff_229]
  norm_num
theorem elliptic_coeff_24961 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24961 = (180:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24961 (by decide)]
  exact coeff_24961
#print axioms elliptic_coeff_24961

theorem coeff_24969 : GPT6FastE2605.fastE2605Coeff1D 24969 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24969 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24969 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24969 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24969 (by decide)]
  exact coeff_24969
#print axioms elliptic_coeff_24969

theorem coeff_24973 : GPT6FastE2605.fastE2605Coeff1D 24973 = (-168:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 13 1921
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 24973 =
    GPT6FastE2605.fastE2605Coeff1D 13 *
    GPT6FastE2605.fastE2605Coeff1D 1921 at h
  rw [h, GPT6Coeff1000.coeff_13, GPT6Coeff5000.coeff_1921]
  norm_num
theorem elliptic_coeff_24973 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24973 = (-168:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24973 (by decide)]
  exact coeff_24973
#print axioms elliptic_coeff_24973

theorem coeff_24977 : GPT6FastE2605.fastE2605Coeff1D 24977 = (238:ℤ) := by decide +kernel
theorem elliptic_coeff_24977 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24977 = (238:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24977 (by decide)]
  exact coeff_24977
#print axioms elliptic_coeff_24977

theorem coeff_24981 : GPT6FastE2605.fastE2605Coeff1D 24981 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24981 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24981 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24981 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24981 (by decide)]
  exact coeff_24981
#print axioms elliptic_coeff_24981

theorem coeff_24989 : GPT6FastE2605.fastE2605Coeff1D 24989 = (10:ℤ) := by decide +kernel
theorem elliptic_coeff_24989 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24989 = (10:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24989 (by decide)]
  exact coeff_24989
#print axioms elliptic_coeff_24989

theorem coeff_24993 : GPT6FastE2605.fastE2605Coeff1D 24993 = (-174:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 9 2777
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 24993 =
    GPT6FastE2605.fastE2605Coeff1D 9 *
    GPT6FastE2605.fastE2605Coeff1D 2777 at h
  rw [h, GPT6Coeff1000.coeff_9, GPT6Coeff5000.coeff_2777]
  norm_num
theorem elliptic_coeff_24993 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24993 = (-174:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24993 (by decide)]
  exact coeff_24993
#print axioms elliptic_coeff_24993

theorem coeff_24997 : GPT6FastE2605.fastE2605Coeff1D 24997 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24997 7
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24997 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24997 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24997 (by decide)]
  exact coeff_24997
#print axioms elliptic_coeff_24997

end GPT6Coeff25000
