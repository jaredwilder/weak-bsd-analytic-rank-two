import E2605FastOneDimAllCoefficients
/-! E2605 actual coefficient batch 1001..5000; shard 004.
All suggested integer values from independent untrusted CSV; each
is VERIFIED by Lean kernel reduction of the 1D Gaussian evaluator.
NO native_decide, no external proof assumptions. -/
namespace GPT6Coeff5000
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem coeff_1401 : GPT6FastE2605.fastE2605Coeff1D 1401 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1401 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1401 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1401 (by decide)]
  exact coeff_1401
#print axioms elliptic_coeff_1401

theorem coeff_1409 : GPT6FastE2605.fastE2605Coeff1D 1409 = (-50:ℤ) := by decide +kernel
theorem elliptic_coeff_1409 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1409 = (-50:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1409 (by decide)]
  exact coeff_1409
#print axioms elliptic_coeff_1409

theorem coeff_1413 : GPT6FastE2605.fastE2605Coeff1D 1413 = (-66:ℤ) := by decide +kernel
theorem elliptic_coeff_1413 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1413 = (-66:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1413 (by decide)]
  exact coeff_1413
#print axioms elliptic_coeff_1413

theorem coeff_1417 : GPT6FastE2605.fastE2605Coeff1D 1417 = (36:ℤ) := by decide +kernel
theorem elliptic_coeff_1417 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1417 = (36:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1417 (by decide)]
  exact coeff_1417
#print axioms elliptic_coeff_1417

theorem coeff_1421 : GPT6FastE2605.fastE2605Coeff1D 1421 = (70:ℤ) := by decide +kernel
theorem elliptic_coeff_1421 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1421 = (70:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1421 (by decide)]
  exact coeff_1421
#print axioms elliptic_coeff_1421

theorem coeff_1429 : GPT6FastE2605.fastE2605Coeff1D 1429 = (-46:ℤ) := by decide +kernel
theorem elliptic_coeff_1429 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1429 = (-46:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1429 (by decide)]
  exact coeff_1429
#print axioms elliptic_coeff_1429

theorem coeff_1433 : GPT6FastE2605.fastE2605Coeff1D 1433 = (-74:ℤ) := by decide +kernel
theorem elliptic_coeff_1433 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1433 = (-74:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1433 (by decide)]
  exact coeff_1433
#print axioms elliptic_coeff_1433

theorem coeff_1437 : GPT6FastE2605.fastE2605Coeff1D 1437 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1437 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1437 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1437 (by decide)]
  exact coeff_1437
#print axioms elliptic_coeff_1437

theorem coeff_1441 : GPT6FastE2605.fastE2605Coeff1D 1441 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1441 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1441 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1441 (by decide)]
  exact coeff_1441
#print axioms elliptic_coeff_1441

theorem coeff_1449 : GPT6FastE2605.fastE2605Coeff1D 1449 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1449 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1449 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1449 (by decide)]
  exact coeff_1449
#print axioms elliptic_coeff_1449

theorem coeff_1453 : GPT6FastE2605.fastE2605Coeff1D 1453 = (-6:ℤ) := by decide +kernel
theorem elliptic_coeff_1453 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1453 = (-6:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1453 (by decide)]
  exact coeff_1453
#print axioms elliptic_coeff_1453

theorem coeff_1457 : GPT6FastE2605.fastE2605Coeff1D 1457 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1457 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1457 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1457 (by decide)]
  exact coeff_1457
#print axioms elliptic_coeff_1457

theorem coeff_1461 : GPT6FastE2605.fastE2605Coeff1D 1461 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1461 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1461 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1461 (by decide)]
  exact coeff_1461
#print axioms elliptic_coeff_1461

theorem coeff_1469 : GPT6FastE2605.fastE2605Coeff1D 1469 = (-84:ℤ) := by decide +kernel
theorem elliptic_coeff_1469 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1469 = (-84:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1469 (by decide)]
  exact coeff_1469
#print axioms elliptic_coeff_1469

theorem coeff_1473 : GPT6FastE2605.fastE2605Coeff1D 1473 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1473 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1473 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1473 (by decide)]
  exact coeff_1473
#print axioms elliptic_coeff_1473

theorem coeff_1477 : GPT6FastE2605.fastE2605Coeff1D 1477 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1477 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1477 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1477 (by decide)]
  exact coeff_1477
#print axioms elliptic_coeff_1477

theorem coeff_1481 : GPT6FastE2605.fastE2605Coeff1D 1481 = (70:ℤ) := by decide +kernel
theorem elliptic_coeff_1481 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1481 = (70:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1481 (by decide)]
  exact coeff_1481
#print axioms elliptic_coeff_1481

theorem coeff_1489 : GPT6FastE2605.fastE2605Coeff1D 1489 = (66:ℤ) := by decide +kernel
theorem elliptic_coeff_1489 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1489 = (66:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1489 (by decide)]
  exact coeff_1489
#print axioms elliptic_coeff_1489

theorem coeff_1493 : GPT6FastE2605.fastE2605Coeff1D 1493 = (14:ℤ) := by decide +kernel
theorem elliptic_coeff_1493 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1493 = (14:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1493 (by decide)]
  exact coeff_1493
#print axioms elliptic_coeff_1493

theorem coeff_1497 : GPT6FastE2605.fastE2605Coeff1D 1497 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1497 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1497 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1497 (by decide)]
  exact coeff_1497
#print axioms elliptic_coeff_1497

end GPT6Coeff5000
