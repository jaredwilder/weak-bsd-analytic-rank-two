import E2605FastOneDimAllCoefficients
/-! E2605 actual coefficient batch 1001..5000; shard 024.
All suggested integer values from independent untrusted CSV; each
is VERIFIED by Lean kernel reduction of the 1D Gaussian evaluator.
NO native_decide, no external proof assumptions. -/
namespace GPT6Coeff5000
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem coeff_3401 : GPT6FastE2605.fastE2605Coeff1D 3401 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_3401 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3401 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3401 (by decide)]
  exact coeff_3401
#print axioms elliptic_coeff_3401

theorem coeff_3409 : GPT6FastE2605.fastE2605Coeff1D 3409 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_3409 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3409 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3409 (by decide)]
  exact coeff_3409
#print axioms elliptic_coeff_3409

theorem coeff_3413 : GPT6FastE2605.fastE2605Coeff1D 3413 = (-14:ℤ) := by decide +kernel
theorem elliptic_coeff_3413 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3413 = (-14:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3413 (by decide)]
  exact coeff_3413
#print axioms elliptic_coeff_3413

theorem coeff_3417 : GPT6FastE2605.fastE2605Coeff1D 3417 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_3417 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3417 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3417 (by decide)]
  exact coeff_3417
#print axioms elliptic_coeff_3417

theorem coeff_3421 : GPT6FastE2605.fastE2605Coeff1D 3421 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_3421 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3421 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3421 (by decide)]
  exact coeff_3421
#print axioms elliptic_coeff_3421

theorem coeff_3429 : GPT6FastE2605.fastE2605Coeff1D 3429 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_3429 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3429 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3429 (by decide)]
  exact coeff_3429
#print axioms elliptic_coeff_3429

theorem coeff_3433 : GPT6FastE2605.fastE2605Coeff1D 3433 = (-54:ℤ) := by decide +kernel
theorem elliptic_coeff_3433 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3433 = (-54:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3433 (by decide)]
  exact coeff_3433
#print axioms elliptic_coeff_3433

theorem coeff_3437 : GPT6FastE2605.fastE2605Coeff1D 3437 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_3437 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3437 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3437 (by decide)]
  exact coeff_3437
#print axioms elliptic_coeff_3437

theorem coeff_3441 : GPT6FastE2605.fastE2605Coeff1D 3441 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_3441 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3441 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3441 (by decide)]
  exact coeff_3441
#print axioms elliptic_coeff_3441

theorem coeff_3449 : GPT6FastE2605.fastE2605Coeff1D 3449 = (-86:ℤ) := by decide +kernel
theorem elliptic_coeff_3449 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3449 = (-86:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3449 (by decide)]
  exact coeff_3449
#print axioms elliptic_coeff_3449

theorem coeff_3453 : GPT6FastE2605.fastE2605Coeff1D 3453 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_3453 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3453 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3453 (by decide)]
  exact coeff_3453
#print axioms elliptic_coeff_3453

theorem coeff_3457 : GPT6FastE2605.fastE2605Coeff1D 3457 = (-78:ℤ) := by decide +kernel
theorem elliptic_coeff_3457 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3457 = (-78:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3457 (by decide)]
  exact coeff_3457
#print axioms elliptic_coeff_3457

theorem coeff_3461 : GPT6FastE2605.fastE2605Coeff1D 3461 = (-62:ℤ) := by decide +kernel
theorem elliptic_coeff_3461 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3461 = (-62:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3461 (by decide)]
  exact coeff_3461
#print axioms elliptic_coeff_3461

theorem coeff_3469 : GPT6FastE2605.fastE2605Coeff1D 3469 = (90:ℤ) := by decide +kernel
theorem elliptic_coeff_3469 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3469 = (90:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3469 (by decide)]
  exact coeff_3469
#print axioms elliptic_coeff_3469

theorem coeff_3473 : GPT6FastE2605.fastE2605Coeff1D 3473 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_3473 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3473 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3473 (by decide)]
  exact coeff_3473
#print axioms elliptic_coeff_3473

theorem coeff_3477 : GPT6FastE2605.fastE2605Coeff1D 3477 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_3477 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3477 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3477 (by decide)]
  exact coeff_3477
#print axioms elliptic_coeff_3477

theorem coeff_3481 : GPT6FastE2605.fastE2605Coeff1D 3481 = (-59:ℤ) := by decide +kernel
theorem elliptic_coeff_3481 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3481 = (-59:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3481 (by decide)]
  exact coeff_3481
#print axioms elliptic_coeff_3481

theorem coeff_3489 : GPT6FastE2605.fastE2605Coeff1D 3489 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_3489 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3489 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3489 (by decide)]
  exact coeff_3489
#print axioms elliptic_coeff_3489

theorem coeff_3493 : GPT6FastE2605.fastE2605Coeff1D 3493 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_3493 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3493 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3493 (by decide)]
  exact coeff_3493
#print axioms elliptic_coeff_3493

theorem coeff_3497 : GPT6FastE2605.fastE2605Coeff1D 3497 = (-156:ℤ) := by decide +kernel
theorem elliptic_coeff_3497 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3497 = (-156:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3497 (by decide)]
  exact coeff_3497
#print axioms elliptic_coeff_3497

end GPT6Coeff5000
