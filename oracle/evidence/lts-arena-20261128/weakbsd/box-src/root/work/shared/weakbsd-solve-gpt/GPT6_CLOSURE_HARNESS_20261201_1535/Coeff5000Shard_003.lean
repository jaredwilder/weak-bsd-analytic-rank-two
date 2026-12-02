import E2605FastOneDimAllCoefficients
/-! E2605 actual coefficient batch 1001..5000; shard 003.
All suggested integer values from independent untrusted CSV; each
is VERIFIED by Lean kernel reduction of the 1D Gaussian evaluator.
NO native_decide, no external proof assumptions. -/
namespace GPT6Coeff5000
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem coeff_1301 : GPT6FastE2605.fastE2605Coeff1D 1301 = (50:ℤ) := by decide +kernel
theorem elliptic_coeff_1301 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1301 = (50:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1301 (by decide)]
  exact coeff_1301
#print axioms elliptic_coeff_1301

theorem coeff_1309 : GPT6FastE2605.fastE2605Coeff1D 1309 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1309 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1309 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1309 (by decide)]
  exact coeff_1309
#print axioms elliptic_coeff_1309

theorem coeff_1313 : GPT6FastE2605.fastE2605Coeff1D 1313 = (12:ℤ) := by decide +kernel
theorem elliptic_coeff_1313 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1313 = (12:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1313 (by decide)]
  exact coeff_1313
#print axioms elliptic_coeff_1313

theorem coeff_1317 : GPT6FastE2605.fastE2605Coeff1D 1317 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1317 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1317 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1317 (by decide)]
  exact coeff_1317
#print axioms elliptic_coeff_1317

theorem coeff_1321 : GPT6FastE2605.fastE2605Coeff1D 1321 = (10:ℤ) := by decide +kernel
theorem elliptic_coeff_1321 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1321 = (10:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1321 (by decide)]
  exact coeff_1321
#print axioms elliptic_coeff_1321

theorem coeff_1329 : GPT6FastE2605.fastE2605Coeff1D 1329 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1329 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1329 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1329 (by decide)]
  exact coeff_1329
#print axioms elliptic_coeff_1329

theorem coeff_1333 : GPT6FastE2605.fastE2605Coeff1D 1333 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1333 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1333 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1333 (by decide)]
  exact coeff_1333
#print axioms elliptic_coeff_1333

theorem coeff_1337 : GPT6FastE2605.fastE2605Coeff1D 1337 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1337 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1337 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1337 (by decide)]
  exact coeff_1337
#print axioms elliptic_coeff_1337

theorem coeff_1341 : GPT6FastE2605.fastE2605Coeff1D 1341 = (42:ℤ) := by decide +kernel
theorem elliptic_coeff_1341 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1341 = (42:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1341 (by decide)]
  exact coeff_1341
#print axioms elliptic_coeff_1341

theorem coeff_1349 : GPT6FastE2605.fastE2605Coeff1D 1349 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1349 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1349 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1349 (by decide)]
  exact coeff_1349
#print axioms elliptic_coeff_1349

theorem coeff_1353 : GPT6FastE2605.fastE2605Coeff1D 1353 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1353 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1353 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1353 (by decide)]
  exact coeff_1353
#print axioms elliptic_coeff_1353

theorem coeff_1357 : GPT6FastE2605.fastE2605Coeff1D 1357 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1357 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1357 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1357 (by decide)]
  exact coeff_1357
#print axioms elliptic_coeff_1357

theorem coeff_1361 : GPT6FastE2605.fastE2605Coeff1D 1361 = (-62:ℤ) := by decide +kernel
theorem elliptic_coeff_1361 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1361 = (-62:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1361 (by decide)]
  exact coeff_1361
#print axioms elliptic_coeff_1361

theorem coeff_1369 : GPT6FastE2605.fastE2605Coeff1D 1369 = (-33:ℤ) := by decide +kernel
theorem elliptic_coeff_1369 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1369 = (-33:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1369 (by decide)]
  exact coeff_1369
#print axioms elliptic_coeff_1369

theorem coeff_1373 : GPT6FastE2605.fastE2605Coeff1D 1373 = (-74:ℤ) := by decide +kernel
theorem elliptic_coeff_1373 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1373 = (-74:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1373 (by decide)]
  exact coeff_1373
#print axioms elliptic_coeff_1373

theorem coeff_1377 : GPT6FastE2605.fastE2605Coeff1D 1377 = (18:ℤ) := by decide +kernel
theorem elliptic_coeff_1377 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1377 = (18:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1377 (by decide)]
  exact coeff_1377
#print axioms elliptic_coeff_1377

theorem coeff_1381 : GPT6FastE2605.fastE2605Coeff1D 1381 = (-30:ℤ) := by decide +kernel
theorem elliptic_coeff_1381 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1381 = (-30:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1381 (by decide)]
  exact coeff_1381
#print axioms elliptic_coeff_1381

theorem coeff_1389 : GPT6FastE2605.fastE2605Coeff1D 1389 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1389 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1389 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1389 (by decide)]
  exact coeff_1389
#print axioms elliptic_coeff_1389

theorem coeff_1393 : GPT6FastE2605.fastE2605Coeff1D 1393 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1393 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1393 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1393 (by decide)]
  exact coeff_1393
#print axioms elliptic_coeff_1393

theorem coeff_1397 : GPT6FastE2605.fastE2605Coeff1D 1397 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1397 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1397 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1397 (by decide)]
  exact coeff_1397
#print axioms elliptic_coeff_1397

end GPT6Coeff5000
