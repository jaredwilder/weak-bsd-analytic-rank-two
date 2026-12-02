import E2605FastOneDimAllCoefficients
import CMInertZero
import E2605FastMul
import Coeff1000Shard_000
import Coeff1000Shard_004
import Coeff1000Shard_005
import Coeff1000Shard_008
import Coeff5000Shard_004
import Coeff5000Shard_008
import Coeff5000Shard_016
/-! Genuine E2605 coefficient batch 5001..25000; shard 159.
Candidate integer values from independent UNTRUSTED CSV, but each
single actual LFunction coefficient equality independently kernel checked
via the certified one-dimensional Gaussian integer evaluator.
NO native_decide, no external proof assumptions. -/
namespace GPT6Coeff25000
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem coeff_24117 : GPT6FastE2605.fastE2605Coeff1D 24117 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24117 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24117 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24117 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24117 (by decide)]
  exact coeff_24117
#print axioms elliptic_coeff_24117

theorem coeff_24121 : GPT6FastE2605.fastE2605Coeff1D 24121 = (-150:ℤ) := by decide +kernel
theorem elliptic_coeff_24121 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24121 = (-150:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24121 (by decide)]
  exact coeff_24121
#print axioms elliptic_coeff_24121

theorem coeff_24129 : GPT6FastE2605.fastE2605Coeff1D 24129 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24129 7
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24129 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24129 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24129 (by decide)]
  exact coeff_24129
#print axioms elliptic_coeff_24129

theorem coeff_24133 : GPT6FastE2605.fastE2605Coeff1D 24133 = (126:ℤ) := by decide +kernel
theorem elliptic_coeff_24133 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24133 = (126:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24133 (by decide)]
  exact coeff_24133
#print axioms elliptic_coeff_24133

theorem coeff_24137 : GPT6FastE2605.fastE2605Coeff1D 24137 = (298:ℤ) := by decide +kernel
theorem elliptic_coeff_24137 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24137 = (298:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24137 (by decide)]
  exact coeff_24137
#print axioms elliptic_coeff_24137

theorem coeff_24141 : GPT6FastE2605.fastE2605Coeff1D 24141 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24141 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24141 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24141 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24141 (by decide)]
  exact coeff_24141
#print axioms elliptic_coeff_24141

theorem coeff_24149 : GPT6FastE2605.fastE2605Coeff1D 24149 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24149 19
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24149 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24149 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24149 (by decide)]
  exact coeff_24149
#print axioms elliptic_coeff_24149

theorem coeff_24153 : GPT6FastE2605.fastE2605Coeff1D 24153 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24153 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24153 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24153 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24153 (by decide)]
  exact coeff_24153
#print axioms elliptic_coeff_24153

theorem coeff_24157 : GPT6FastE2605.fastE2605Coeff1D 24157 = (140:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 17 1421
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 24157 =
    GPT6FastE2605.fastE2605Coeff1D 17 *
    GPT6FastE2605.fastE2605Coeff1D 1421 at h
  rw [h, GPT6Coeff1000.coeff_17, GPT6Coeff5000.coeff_1421]
  norm_num
theorem elliptic_coeff_24157 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24157 = (140:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24157 (by decide)]
  exact coeff_24157
#print axioms elliptic_coeff_24157

theorem coeff_24161 : GPT6FastE2605.fastE2605Coeff1D 24161 = (-52:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 37 653
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 24161 =
    GPT6FastE2605.fastE2605Coeff1D 37 *
    GPT6FastE2605.fastE2605Coeff1D 653 at h
  rw [h, GPT6Coeff1000.coeff_37, GPT6Coeff1000.coeff_653]
  norm_num
theorem elliptic_coeff_24161 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24161 = (-52:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24161 (by decide)]
  exact coeff_24161
#print axioms elliptic_coeff_24161

theorem coeff_24169 : GPT6FastE2605.fastE2605Coeff1D 24169 = (310:ℤ) := by decide +kernel
theorem elliptic_coeff_24169 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24169 = (310:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24169 (by decide)]
  exact coeff_24169
#print axioms elliptic_coeff_24169

theorem coeff_24173 : GPT6FastE2605.fastE2605Coeff1D 24173 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24173 23
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24173 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24173 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24173 (by decide)]
  exact coeff_24173
#print axioms elliptic_coeff_24173

theorem coeff_24177 : GPT6FastE2605.fastE2605Coeff1D 24177 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24177 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24177 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24177 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24177 (by decide)]
  exact coeff_24177
#print axioms elliptic_coeff_24177

theorem coeff_24181 : GPT6FastE2605.fastE2605Coeff1D 24181 = (82:ℤ) := by decide +kernel
theorem elliptic_coeff_24181 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24181 = (82:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24181 (by decide)]
  exact coeff_24181
#print axioms elliptic_coeff_24181

theorem coeff_24189 : GPT6FastE2605.fastE2605Coeff1D 24189 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24189 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24189 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24189 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24189 (by decide)]
  exact coeff_24189
#print axioms elliptic_coeff_24189

theorem coeff_24193 : GPT6FastE2605.fastE2605Coeff1D 24193 = (372:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 13 1861
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 24193 =
    GPT6FastE2605.fastE2605Coeff1D 13 *
    GPT6FastE2605.fastE2605Coeff1D 1861 at h
  rw [h, GPT6Coeff1000.coeff_13, GPT6Coeff5000.coeff_1861]
  norm_num
theorem elliptic_coeff_24193 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24193 = (372:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24193 (by decide)]
  exact coeff_24193
#print axioms elliptic_coeff_24193

theorem coeff_24197 : GPT6FastE2605.fastE2605Coeff1D 24197 = (-158:ℤ) := by decide +kernel
theorem elliptic_coeff_24197 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24197 = (-158:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24197 (by decide)]
  exact coeff_24197
#print axioms elliptic_coeff_24197

theorem coeff_24201 : GPT6FastE2605.fastE2605Coeff1D 24201 = (-198:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 9 2689
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 24201 =
    GPT6FastE2605.fastE2605Coeff1D 9 *
    GPT6FastE2605.fastE2605Coeff1D 2689 at h
  rw [h, GPT6Coeff1000.coeff_9, GPT6Coeff5000.coeff_2689]
  norm_num
theorem elliptic_coeff_24201 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24201 = (-198:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24201 (by decide)]
  exact coeff_24201
#print axioms elliptic_coeff_24201

theorem coeff_24209 : GPT6FastE2605.fastE2605Coeff1D 24209 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24209 43
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24209 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24209 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24209 (by decide)]
  exact coeff_24209
#print axioms elliptic_coeff_24209

theorem coeff_24213 : GPT6FastE2605.fastE2605Coeff1D 24213 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24213 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24213 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24213 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24213 (by decide)]
  exact coeff_24213
#print axioms elliptic_coeff_24213

theorem coeff_24217 : GPT6FastE2605.fastE2605Coeff1D 24217 = (-380:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 61 397
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 24217 =
    GPT6FastE2605.fastE2605Coeff1D 61 *
    GPT6FastE2605.fastE2605Coeff1D 397 at h
  rw [h, GPT6Coeff1000.coeff_61, GPT6Coeff1000.coeff_397]
  norm_num
theorem elliptic_coeff_24217 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24217 = (-380:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24217 (by decide)]
  exact coeff_24217
#print axioms elliptic_coeff_24217

theorem coeff_24221 : GPT6FastE2605.fastE2605Coeff1D 24221 = (588:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 53 457
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 24221 =
    GPT6FastE2605.fastE2605Coeff1D 53 *
    GPT6FastE2605.fastE2605Coeff1D 457 at h
  rw [h, GPT6Coeff1000.coeff_53, GPT6Coeff1000.coeff_457]
  norm_num
theorem elliptic_coeff_24221 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24221 = (588:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24221 (by decide)]
  exact coeff_24221
#print axioms elliptic_coeff_24221

theorem coeff_24229 : GPT6FastE2605.fastE2605Coeff1D 24229 = (254:ℤ) := by decide +kernel
theorem elliptic_coeff_24229 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24229 = (254:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24229 (by decide)]
  exact coeff_24229
#print axioms elliptic_coeff_24229

theorem coeff_24233 : GPT6FastE2605.fastE2605Coeff1D 24233 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 24233 11
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_24233 : (FearlessSquarefreeAnalytic.W 2605).LFunction 24233 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 24233 (by decide)]
  exact coeff_24233
#print axioms elliptic_coeff_24233

end GPT6Coeff25000
