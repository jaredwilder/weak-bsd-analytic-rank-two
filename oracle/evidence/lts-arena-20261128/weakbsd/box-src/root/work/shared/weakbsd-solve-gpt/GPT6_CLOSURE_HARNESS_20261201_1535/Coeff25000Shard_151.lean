import E2605FastOneDimAllCoefficients
import CMInertZero
import E2605FastMul
import Coeff1000Shard_000
import Coeff5000Shard_003
import Coeff5000Shard_007
import Coeff5000Shard_015
/-! Genuine E2605 coefficient batch 5001..25000; shard 151.
Candidate integer values from independent UNTRUSTED CSV, but each
single actual LFunction coefficient equality independently kernel checked
via the certified one-dimensional Gaussian integer evaluator.
NO native_decide, no external proof assumptions. -/
namespace GPT6Coeff25000
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem coeff_23157 : GPT6FastE2605.fastE2605Coeff1D 23157 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23157 31
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23157 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23157 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23157 (by decide)]
  exact coeff_23157
#print axioms elliptic_coeff_23157

theorem coeff_23161 : GPT6FastE2605.fastE2605Coeff1D 23161 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23161 19
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23161 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23161 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23161 (by decide)]
  exact coeff_23161
#print axioms elliptic_coeff_23161

theorem coeff_23169 : GPT6FastE2605.fastE2605Coeff1D 23169 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23169 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23169 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23169 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23169 (by decide)]
  exact coeff_23169
#print axioms elliptic_coeff_23169

theorem coeff_23173 : GPT6FastE2605.fastE2605Coeff1D 23173 = (-226:ℤ) := by decide +kernel
theorem elliptic_coeff_23173 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23173 = (-226:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23173 (by decide)]
  exact coeff_23173
#print axioms elliptic_coeff_23173

theorem coeff_23177 : GPT6FastE2605.fastE2605Coeff1D 23177 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23177 11
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23177 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23177 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23177 (by decide)]
  exact coeff_23177
#print axioms elliptic_coeff_23177

theorem coeff_23181 : GPT6FastE2605.fastE2605Coeff1D 23181 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23181 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23181 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23181 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23181 (by decide)]
  exact coeff_23181
#print axioms elliptic_coeff_23181

theorem coeff_23189 : GPT6FastE2605.fastE2605Coeff1D 23189 = (110:ℤ) := by decide +kernel
theorem elliptic_coeff_23189 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23189 = (110:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23189 (by decide)]
  exact coeff_23189
#print axioms elliptic_coeff_23189

theorem coeff_23193 : GPT6FastE2605.fastE2605Coeff1D 23193 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23193 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23193 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23193 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23193 (by decide)]
  exact coeff_23193
#print axioms elliptic_coeff_23193

theorem coeff_23197 : GPT6FastE2605.fastE2605Coeff1D 23197 = (202:ℤ) := by decide +kernel
theorem elliptic_coeff_23197 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23197 = (202:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23197 (by decide)]
  exact coeff_23197
#print axioms elliptic_coeff_23197

theorem coeff_23201 : GPT6FastE2605.fastE2605Coeff1D 23201 = (302:ℤ) := by decide +kernel
theorem elliptic_coeff_23201 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23201 = (302:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23201 (by decide)]
  exact coeff_23201
#print axioms elliptic_coeff_23201

theorem coeff_23209 : GPT6FastE2605.fastE2605Coeff1D 23209 = (-294:ℤ) := by decide +kernel
theorem elliptic_coeff_23209 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23209 = (-294:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23209 (by decide)]
  exact coeff_23209
#print axioms elliptic_coeff_23209

theorem coeff_23213 : GPT6FastE2605.fastE2605Coeff1D 23213 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23213 139
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23213 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23213 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23213 (by decide)]
  exact coeff_23213
#print axioms elliptic_coeff_23213

theorem coeff_23217 : GPT6FastE2605.fastE2605Coeff1D 23217 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23217 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23217 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23217 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23217 (by decide)]
  exact coeff_23217
#print axioms elliptic_coeff_23217

theorem coeff_23221 : GPT6FastE2605.fastE2605Coeff1D 23221 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23221 11
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23221 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23221 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23221 (by decide)]
  exact coeff_23221
#print axioms elliptic_coeff_23221

theorem coeff_23229 : GPT6FastE2605.fastE2605Coeff1D 23229 = (-300:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 9 2581
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 23229 =
    GPT6FastE2605.fastE2605Coeff1D 9 *
    GPT6FastE2605.fastE2605Coeff1D 2581 at h
  rw [h, GPT6Coeff1000.coeff_9, GPT6Coeff5000.coeff_2581]
  norm_num
theorem elliptic_coeff_23229 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23229 = (-300:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23229 (by decide)]
  exact coeff_23229
#print axioms elliptic_coeff_23229

theorem coeff_23233 : GPT6FastE2605.fastE2605Coeff1D 23233 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23233 7
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23233 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23233 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23233 (by decide)]
  exact coeff_23233
#print axioms elliptic_coeff_23233

theorem coeff_23237 : GPT6FastE2605.fastE2605Coeff1D 23237 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23237 19
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23237 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23237 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23237 (by decide)]
  exact coeff_23237
#print axioms elliptic_coeff_23237

theorem coeff_23241 : GPT6FastE2605.fastE2605Coeff1D 23241 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23241 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23241 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23241 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23241 (by decide)]
  exact coeff_23241
#print axioms elliptic_coeff_23241

theorem coeff_23249 : GPT6FastE2605.fastE2605Coeff1D 23249 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23249 67
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23249 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23249 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23249 (by decide)]
  exact coeff_23249
#print axioms elliptic_coeff_23249

theorem coeff_23253 : GPT6FastE2605.fastE2605Coeff1D 23253 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23253 3
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23253 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23253 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23253 (by decide)]
  exact coeff_23253
#print axioms elliptic_coeff_23253

theorem coeff_23257 : GPT6FastE2605.fastE2605Coeff1D 23257 = (60:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 13 1789
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 23257 =
    GPT6FastE2605.fastE2605Coeff1D 13 *
    GPT6FastE2605.fastE2605Coeff1D 1789 at h
  rw [h, GPT6Coeff1000.coeff_13, GPT6Coeff5000.coeff_1789]
  norm_num
theorem elliptic_coeff_23257 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23257 = (60:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23257 (by decide)]
  exact coeff_23257
#print axioms elliptic_coeff_23257

theorem coeff_23261 : GPT6FastE2605.fastE2605Coeff1D 23261 = (0:ℤ) := by
  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation 23261 7
    (by decide) (by decide) (by decide) (by decide)
theorem elliptic_coeff_23261 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23261 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23261 (by decide)]
  exact coeff_23261
#print axioms elliptic_coeff_23261

theorem coeff_23269 : GPT6FastE2605.fastE2605Coeff1D 23269 = (-130:ℤ) := by decide +kernel
theorem elliptic_coeff_23269 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23269 = (-130:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23269 (by decide)]
  exact coeff_23269
#print axioms elliptic_coeff_23269

theorem coeff_23273 : GPT6FastE2605.fastE2605Coeff1D 23273 = (-66:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime 17 1369
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D 23273 =
    GPT6FastE2605.fastE2605Coeff1D 17 *
    GPT6FastE2605.fastE2605Coeff1D 1369 at h
  rw [h, GPT6Coeff1000.coeff_17, GPT6Coeff5000.coeff_1369]
  norm_num
theorem elliptic_coeff_23273 : (FearlessSquarefreeAnalytic.W 2605).LFunction 23273 = (-66:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 23273 (by decide)]
  exact coeff_23273
#print axioms elliptic_coeff_23273

end GPT6Coeff25000
