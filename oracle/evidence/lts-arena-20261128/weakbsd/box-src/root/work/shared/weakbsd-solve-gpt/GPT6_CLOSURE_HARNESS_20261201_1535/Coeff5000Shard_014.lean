import E2605FastOneDimAllCoefficients
/-! E2605 actual coefficient batch 1001..5000; shard 014.
All suggested integer values from independent untrusted CSV; each
is VERIFIED by Lean kernel reduction of the 1D Gaussian evaluator.
NO native_decide, no external proof assumptions. -/
namespace GPT6Coeff5000
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem coeff_2401 : GPT6FastE2605.fastE2605Coeff1D 2401 = (49:ℤ) := by decide +kernel
theorem elliptic_coeff_2401 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2401 = (49:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2401 (by decide)]
  exact coeff_2401
#print axioms elliptic_coeff_2401

theorem coeff_2409 : GPT6FastE2605.fastE2605Coeff1D 2409 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_2409 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2409 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2409 (by decide)]
  exact coeff_2409
#print axioms elliptic_coeff_2409

theorem coeff_2413 : GPT6FastE2605.fastE2605Coeff1D 2413 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_2413 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2413 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2413 (by decide)]
  exact coeff_2413
#print axioms elliptic_coeff_2413

theorem coeff_2417 : GPT6FastE2605.fastE2605Coeff1D 2417 = (-98:ℤ) := by decide +kernel
theorem elliptic_coeff_2417 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2417 = (-98:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2417 (by decide)]
  exact coeff_2417
#print axioms elliptic_coeff_2417

theorem coeff_2421 : GPT6FastE2605.fastE2605Coeff1D 2421 = (-78:ℤ) := by decide +kernel
theorem elliptic_coeff_2421 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2421 = (-78:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2421 (by decide)]
  exact coeff_2421
#print axioms elliptic_coeff_2421

theorem coeff_2429 : GPT6FastE2605.fastE2605Coeff1D 2429 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_2429 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2429 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2429 (by decide)]
  exact coeff_2429
#print axioms elliptic_coeff_2429

theorem coeff_2433 : GPT6FastE2605.fastE2605Coeff1D 2433 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_2433 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2433 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2433 (by decide)]
  exact coeff_2433
#print axioms elliptic_coeff_2433

theorem coeff_2437 : GPT6FastE2605.fastE2605Coeff1D 2437 = (98:ℤ) := by decide +kernel
theorem elliptic_coeff_2437 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2437 = (98:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2437 (by decide)]
  exact coeff_2437
#print axioms elliptic_coeff_2437

theorem coeff_2441 : GPT6FastE2605.fastE2605Coeff1D 2441 = (-58:ℤ) := by decide +kernel
theorem elliptic_coeff_2441 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2441 = (-58:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2441 (by decide)]
  exact coeff_2441
#print axioms elliptic_coeff_2441

theorem coeff_2449 : GPT6FastE2605.fastE2605Coeff1D 2449 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_2449 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2449 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2449 (by decide)]
  exact coeff_2449
#print axioms elliptic_coeff_2449

theorem coeff_2453 : GPT6FastE2605.fastE2605Coeff1D 2453 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_2453 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2453 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2453 (by decide)]
  exact coeff_2453
#print axioms elliptic_coeff_2453

theorem coeff_2457 : GPT6FastE2605.fastE2605Coeff1D 2457 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_2457 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2457 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2457 (by decide)]
  exact coeff_2457
#print axioms elliptic_coeff_2457

theorem coeff_2461 : GPT6FastE2605.fastE2605Coeff1D 2461 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_2461 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2461 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2461 (by decide)]
  exact coeff_2461
#print axioms elliptic_coeff_2461

theorem coeff_2469 : GPT6FastE2605.fastE2605Coeff1D 2469 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_2469 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2469 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2469 (by decide)]
  exact coeff_2469
#print axioms elliptic_coeff_2469

theorem coeff_2473 : GPT6FastE2605.fastE2605Coeff1D 2473 = (26:ℤ) := by decide +kernel
theorem elliptic_coeff_2473 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2473 = (26:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2473 (by decide)]
  exact coeff_2473
#print axioms elliptic_coeff_2473

theorem coeff_2477 : GPT6FastE2605.fastE2605Coeff1D 2477 = (-38:ℤ) := by decide +kernel
theorem elliptic_coeff_2477 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2477 = (-38:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2477 (by decide)]
  exact coeff_2477
#print axioms elliptic_coeff_2477

theorem coeff_2481 : GPT6FastE2605.fastE2605Coeff1D 2481 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_2481 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2481 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2481 (by decide)]
  exact coeff_2481
#print axioms elliptic_coeff_2481

theorem coeff_2489 : GPT6FastE2605.fastE2605Coeff1D 2489 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_2489 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2489 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2489 (by decide)]
  exact coeff_2489
#print axioms elliptic_coeff_2489

theorem coeff_2493 : GPT6FastE2605.fastE2605Coeff1D 2493 = (54:ℤ) := by decide +kernel
theorem elliptic_coeff_2493 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2493 = (54:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2493 (by decide)]
  exact coeff_2493
#print axioms elliptic_coeff_2493

theorem coeff_2497 : GPT6FastE2605.fastE2605Coeff1D 2497 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_2497 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2497 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2497 (by decide)]
  exact coeff_2497
#print axioms elliptic_coeff_2497

end GPT6Coeff5000
