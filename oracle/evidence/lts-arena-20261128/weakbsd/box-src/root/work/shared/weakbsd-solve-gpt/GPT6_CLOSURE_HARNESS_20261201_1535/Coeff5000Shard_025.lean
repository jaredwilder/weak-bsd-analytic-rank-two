import E2605FastOneDimAllCoefficients
/-! E2605 actual coefficient batch 1001..5000; shard 025.
All suggested integer values from independent untrusted CSV; each
is VERIFIED by Lean kernel reduction of the 1D Gaussian evaluator.
NO native_decide, no external proof assumptions. -/
namespace GPT6Coeff5000
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem coeff_3501 : GPT6FastE2605.fastE2605Coeff1D 3501 = (-102:ℤ) := by decide +kernel
theorem elliptic_coeff_3501 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3501 = (-102:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3501 (by decide)]
  exact coeff_3501
#print axioms elliptic_coeff_3501

theorem coeff_3509 : GPT6FastE2605.fastE2605Coeff1D 3509 = (110:ℤ) := by decide +kernel
theorem elliptic_coeff_3509 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3509 = (110:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3509 (by decide)]
  exact coeff_3509
#print axioms elliptic_coeff_3509

theorem coeff_3513 : GPT6FastE2605.fastE2605Coeff1D 3513 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_3513 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3513 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3513 (by decide)]
  exact coeff_3513
#print axioms elliptic_coeff_3513

theorem coeff_3517 : GPT6FastE2605.fastE2605Coeff1D 3517 = (-118:ℤ) := by decide +kernel
theorem elliptic_coeff_3517 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3517 = (-118:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3517 (by decide)]
  exact coeff_3517
#print axioms elliptic_coeff_3517

theorem coeff_3521 : GPT6FastE2605.fastE2605Coeff1D 3521 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_3521 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3521 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3521 (by decide)]
  exact coeff_3521
#print axioms elliptic_coeff_3521

theorem coeff_3529 : GPT6FastE2605.fastE2605Coeff1D 3529 = (-70:ℤ) := by decide +kernel
theorem elliptic_coeff_3529 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3529 = (-70:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3529 (by decide)]
  exact coeff_3529
#print axioms elliptic_coeff_3529

theorem coeff_3533 : GPT6FastE2605.fastE2605Coeff1D 3533 = (26:ℤ) := by decide +kernel
theorem elliptic_coeff_3533 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3533 = (26:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3533 (by decide)]
  exact coeff_3533
#print axioms elliptic_coeff_3533

theorem coeff_3537 : GPT6FastE2605.fastE2605Coeff1D 3537 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_3537 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3537 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3537 (by decide)]
  exact coeff_3537
#print axioms elliptic_coeff_3537

theorem coeff_3541 : GPT6FastE2605.fastE2605Coeff1D 3541 = (-50:ℤ) := by decide +kernel
theorem elliptic_coeff_3541 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3541 = (-50:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3541 (by decide)]
  exact coeff_3541
#print axioms elliptic_coeff_3541

theorem coeff_3549 : GPT6FastE2605.fastE2605Coeff1D 3549 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_3549 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3549 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3549 (by decide)]
  exact coeff_3549
#print axioms elliptic_coeff_3549

theorem coeff_3553 : GPT6FastE2605.fastE2605Coeff1D 3553 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_3553 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3553 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3553 (by decide)]
  exact coeff_3553
#print axioms elliptic_coeff_3553

theorem coeff_3557 : GPT6FastE2605.fastE2605Coeff1D 3557 = (98:ℤ) := by decide +kernel
theorem elliptic_coeff_3557 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3557 = (98:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3557 (by decide)]
  exact coeff_3557
#print axioms elliptic_coeff_3557

theorem coeff_3561 : GPT6FastE2605.fastE2605Coeff1D 3561 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_3561 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3561 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3561 (by decide)]
  exact coeff_3561
#print axioms elliptic_coeff_3561

theorem coeff_3569 : GPT6FastE2605.fastE2605Coeff1D 3569 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_3569 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3569 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3569 (by decide)]
  exact coeff_3569
#print axioms elliptic_coeff_3569

theorem coeff_3573 : GPT6FastE2605.fastE2605Coeff1D 3573 = (114:ℤ) := by decide +kernel
theorem elliptic_coeff_3573 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3573 = (114:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3573 (by decide)]
  exact coeff_3573
#print axioms elliptic_coeff_3573

theorem coeff_3577 : GPT6FastE2605.fastE2605Coeff1D 3577 = (42:ℤ) := by decide +kernel
theorem elliptic_coeff_3577 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3577 = (42:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3577 (by decide)]
  exact coeff_3577
#print axioms elliptic_coeff_3577

theorem coeff_3581 : GPT6FastE2605.fastE2605Coeff1D 3581 = (-118:ℤ) := by decide +kernel
theorem elliptic_coeff_3581 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3581 = (-118:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3581 (by decide)]
  exact coeff_3581
#print axioms elliptic_coeff_3581

theorem coeff_3589 : GPT6FastE2605.fastE2605Coeff1D 3589 = (-36:ℤ) := by decide +kernel
theorem elliptic_coeff_3589 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3589 = (-36:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3589 (by decide)]
  exact coeff_3589
#print axioms elliptic_coeff_3589

theorem coeff_3593 : GPT6FastE2605.fastE2605Coeff1D 3593 = (106:ℤ) := by decide +kernel
theorem elliptic_coeff_3593 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3593 = (106:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3593 (by decide)]
  exact coeff_3593
#print axioms elliptic_coeff_3593

theorem coeff_3597 : GPT6FastE2605.fastE2605Coeff1D 3597 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_3597 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3597 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3597 (by decide)]
  exact coeff_3597
#print axioms elliptic_coeff_3597

end GPT6Coeff5000
