import E2605FastOneDimAllCoefficients
/-! E2605 actual coefficient batch 1001..5000; shard 035.
All suggested integer values from independent untrusted CSV; each
is VERIFIED by Lean kernel reduction of the 1D Gaussian evaluator.
NO native_decide, no external proof assumptions. -/
namespace GPT6Coeff5000
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem coeff_4501 : GPT6FastE2605.fastE2605Coeff1D 4501 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_4501 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4501 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4501 (by decide)]
  exact coeff_4501
#print axioms elliptic_coeff_4501

theorem coeff_4509 : GPT6FastE2605.fastE2605Coeff1D 4509 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_4509 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4509 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4509 (by decide)]
  exact coeff_4509
#print axioms elliptic_coeff_4509

theorem coeff_4513 : GPT6FastE2605.fastE2605Coeff1D 4513 = (94:ℤ) := by decide +kernel
theorem elliptic_coeff_4513 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4513 = (94:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4513 (by decide)]
  exact coeff_4513
#print axioms elliptic_coeff_4513

theorem coeff_4517 : GPT6FastE2605.fastE2605Coeff1D 4517 = (-98:ℤ) := by decide +kernel
theorem elliptic_coeff_4517 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4517 = (-98:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4517 (by decide)]
  exact coeff_4517
#print axioms elliptic_coeff_4517

theorem coeff_4521 : GPT6FastE2605.fastE2605Coeff1D 4521 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_4521 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4521 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4521 (by decide)]
  exact coeff_4521
#print axioms elliptic_coeff_4521

theorem coeff_4529 : GPT6FastE2605.fastE2605Coeff1D 4529 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_4529 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4529 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4529 (by decide)]
  exact coeff_4529
#print axioms elliptic_coeff_4529

theorem coeff_4533 : GPT6FastE2605.fastE2605Coeff1D 4533 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_4533 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4533 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4533 (by decide)]
  exact coeff_4533
#print axioms elliptic_coeff_4533

theorem coeff_4537 : GPT6FastE2605.fastE2605Coeff1D 4537 = (-60:ℤ) := by decide +kernel
theorem elliptic_coeff_4537 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4537 = (-60:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4537 (by decide)]
  exact coeff_4537
#print axioms elliptic_coeff_4537

theorem coeff_4541 : GPT6FastE2605.fastE2605Coeff1D 4541 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_4541 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4541 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4541 (by decide)]
  exact coeff_4541
#print axioms elliptic_coeff_4541

theorem coeff_4549 : GPT6FastE2605.fastE2605Coeff1D 4549 = (130:ℤ) := by decide +kernel
theorem elliptic_coeff_4549 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4549 = (130:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4549 (by decide)]
  exact coeff_4549
#print axioms elliptic_coeff_4549

theorem coeff_4553 : GPT6FastE2605.fastE2605Coeff1D 4553 = (-220:ℤ) := by decide +kernel
theorem elliptic_coeff_4553 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4553 = (-220:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4553 (by decide)]
  exact coeff_4553
#print axioms elliptic_coeff_4553

theorem coeff_4557 : GPT6FastE2605.fastE2605Coeff1D 4557 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_4557 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4557 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4557 (by decide)]
  exact coeff_4557
#print axioms elliptic_coeff_4557

theorem coeff_4561 : GPT6FastE2605.fastE2605Coeff1D 4561 = (-62:ℤ) := by decide +kernel
theorem elliptic_coeff_4561 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4561 = (-62:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4561 (by decide)]
  exact coeff_4561
#print axioms elliptic_coeff_4561

theorem coeff_4569 : GPT6FastE2605.fastE2605Coeff1D 4569 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_4569 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4569 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4569 (by decide)]
  exact coeff_4569
#print axioms elliptic_coeff_4569

theorem coeff_4573 : GPT6FastE2605.fastE2605Coeff1D 4573 = (52:ℤ) := by decide +kernel
theorem elliptic_coeff_4573 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4573 = (52:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4573 (by decide)]
  exact coeff_4573
#print axioms elliptic_coeff_4573

theorem coeff_4577 : GPT6FastE2605.fastE2605Coeff1D 4577 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_4577 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4577 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4577 (by decide)]
  exact coeff_4577
#print axioms elliptic_coeff_4577

theorem coeff_4581 : GPT6FastE2605.fastE2605Coeff1D 4581 = (-30:ℤ) := by decide +kernel
theorem elliptic_coeff_4581 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4581 = (-30:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4581 (by decide)]
  exact coeff_4581
#print axioms elliptic_coeff_4581

theorem coeff_4589 : GPT6FastE2605.fastE2605Coeff1D 4589 = (204:ℤ) := by decide +kernel
theorem elliptic_coeff_4589 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4589 = (204:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4589 (by decide)]
  exact coeff_4589
#print axioms elliptic_coeff_4589

theorem coeff_4593 : GPT6FastE2605.fastE2605Coeff1D 4593 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_4593 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4593 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4593 (by decide)]
  exact coeff_4593
#print axioms elliptic_coeff_4593

theorem coeff_4597 : GPT6FastE2605.fastE2605Coeff1D 4597 = (-82:ℤ) := by decide +kernel
theorem elliptic_coeff_4597 : (FearlessSquarefreeAnalytic.W 2605).LFunction 4597 = (-82:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 4597 (by decide)]
  exact coeff_4597
#print axioms elliptic_coeff_4597

end GPT6Coeff5000
