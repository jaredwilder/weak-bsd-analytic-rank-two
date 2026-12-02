import E2605FastOneDimAllCoefficients
/-! E2605 actual coefficient batch 1001..5000; shard 034.
All suggested integer values from independent untrusted CSV; each
is VERIFIED by Lean kernel reduction of the 1D Gaussian evaluator.
NO native_decide, no external proof assumptions. -/
namespace GPT6Coeff5000
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem coeff_4401 : GPT6FastE2605.fastE2605Coeff1D 4401 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_4401 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4401 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4401 (by decide)]
  exact coeff_4401
#print axioms elliptic_coeff_4401

theorem coeff_4409 : GPT6FastE2605.fastE2605Coeff1D 4409 = (-106:ℤ) := by decide +kernel
theorem elliptic_coeff_4409 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4409 = (-106:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4409 (by decide)]
  exact coeff_4409
#print axioms elliptic_coeff_4409

theorem coeff_4413 : GPT6FastE2605.fastE2605Coeff1D 4413 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_4413 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4413 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4413 (by decide)]
  exact coeff_4413
#print axioms elliptic_coeff_4413

theorem coeff_4417 : GPT6FastE2605.fastE2605Coeff1D 4417 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_4417 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4417 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4417 (by decide)]
  exact coeff_4417
#print axioms elliptic_coeff_4417

theorem coeff_4421 : GPT6FastE2605.fastE2605Coeff1D 4421 = (130:ℤ) := by decide +kernel
theorem elliptic_coeff_4421 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4421 = (130:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4421 (by decide)]
  exact coeff_4421
#print axioms elliptic_coeff_4421

theorem coeff_4429 : GPT6FastE2605.fastE2605Coeff1D 4429 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_4429 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4429 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4429 (by decide)]
  exact coeff_4429
#print axioms elliptic_coeff_4429

theorem coeff_4433 : GPT6FastE2605.fastE2605Coeff1D 4433 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_4433 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4433 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4433 (by decide)]
  exact coeff_4433
#print axioms elliptic_coeff_4433

theorem coeff_4437 : GPT6FastE2605.fastE2605Coeff1D 4437 = (60:ℤ) := by decide +kernel
theorem elliptic_coeff_4437 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4437 = (60:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4437 (by decide)]
  exact coeff_4437
#print axioms elliptic_coeff_4437

theorem coeff_4441 : GPT6FastE2605.fastE2605Coeff1D 4441 = (58:ℤ) := by decide +kernel
theorem elliptic_coeff_4441 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4441 = (58:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4441 (by decide)]
  exact coeff_4441
#print axioms elliptic_coeff_4441

theorem coeff_4449 : GPT6FastE2605.fastE2605Coeff1D 4449 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_4449 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4449 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4449 (by decide)]
  exact coeff_4449
#print axioms elliptic_coeff_4449

theorem coeff_4453 : GPT6FastE2605.fastE2605Coeff1D 4453 = (-60:ℤ) := by decide +kernel
theorem elliptic_coeff_4453 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4453 = (-60:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4453 (by decide)]
  exact coeff_4453
#print axioms elliptic_coeff_4453

theorem coeff_4457 : GPT6FastE2605.fastE2605Coeff1D 4457 = (38:ℤ) := by decide +kernel
theorem elliptic_coeff_4457 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4457 = (38:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4457 (by decide)]
  exact coeff_4457
#print axioms elliptic_coeff_4457

theorem coeff_4461 : GPT6FastE2605.fastE2605Coeff1D 4461 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_4461 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4461 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4461 (by decide)]
  exact coeff_4461
#print axioms elliptic_coeff_4461

theorem coeff_4469 : GPT6FastE2605.fastE2605Coeff1D 4469 = (60:ℤ) := by decide +kernel
theorem elliptic_coeff_4469 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4469 = (60:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4469 (by decide)]
  exact coeff_4469
#print axioms elliptic_coeff_4469

theorem coeff_4473 : GPT6FastE2605.fastE2605Coeff1D 4473 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_4473 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4473 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4473 (by decide)]
  exact coeff_4473
#print axioms elliptic_coeff_4473

theorem coeff_4477 : GPT6FastE2605.fastE2605Coeff1D 4477 = (-22:ℤ) := by decide +kernel
theorem elliptic_coeff_4477 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4477 = (-22:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4477 (by decide)]
  exact coeff_4477
#print axioms elliptic_coeff_4477

theorem coeff_4481 : GPT6FastE2605.fastE2605Coeff1D 4481 = (130:ℤ) := by decide +kernel
theorem elliptic_coeff_4481 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4481 = (130:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4481 (by decide)]
  exact coeff_4481
#print axioms elliptic_coeff_4481

theorem coeff_4489 : GPT6FastE2605.fastE2605Coeff1D 4489 = (-67:ℤ) := by decide +kernel
theorem elliptic_coeff_4489 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4489 = (-67:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4489 (by decide)]
  exact coeff_4489
#print axioms elliptic_coeff_4489

theorem coeff_4493 : GPT6FastE2605.fastE2605Coeff1D 4493 = (-134:ℤ) := by decide +kernel
theorem elliptic_coeff_4493 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4493 = (-134:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4493 (by decide)]
  exact coeff_4493
#print axioms elliptic_coeff_4493

theorem coeff_4497 : GPT6FastE2605.fastE2605Coeff1D 4497 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_4497 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4497 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4497 (by decide)]
  exact coeff_4497
#print axioms elliptic_coeff_4497

end GPT6Coeff5000
