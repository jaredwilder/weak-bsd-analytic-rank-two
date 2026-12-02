import E2605FastOneDimAllCoefficients
/-! E2605 actual coefficient batch 1001..5000; shard 015.
All suggested integer values from independent untrusted CSV; each
is VERIFIED by Lean kernel reduction of the 1D Gaussian evaluator.
NO native_decide, no external proof assumptions. -/
namespace GPT6Coeff5000
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem coeff_2501 : GPT6FastE2605.fastE2605Coeff1D 2501 = (-100:ℤ) := by decide +kernel
theorem elliptic_coeff_2501 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2501 = (-100:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2501 (by decide)]
  exact coeff_2501
#print axioms elliptic_coeff_2501

theorem coeff_2509 : GPT6FastE2605.fastE2605Coeff1D 2509 = (84:ℤ) := by decide +kernel
theorem elliptic_coeff_2509 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2509 = (84:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2509 (by decide)]
  exact coeff_2509
#print axioms elliptic_coeff_2509

theorem coeff_2513 : GPT6FastE2605.fastE2605Coeff1D 2513 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_2513 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2513 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2513 (by decide)]
  exact coeff_2513
#print axioms elliptic_coeff_2513

theorem coeff_2517 : GPT6FastE2605.fastE2605Coeff1D 2517 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_2517 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2517 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2517 (by decide)]
  exact coeff_2517
#print axioms elliptic_coeff_2517

theorem coeff_2521 : GPT6FastE2605.fastE2605Coeff1D 2521 = (-70:ℤ) := by decide +kernel
theorem elliptic_coeff_2521 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2521 = (-70:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2521 (by decide)]
  exact coeff_2521
#print axioms elliptic_coeff_2521

theorem coeff_2529 : GPT6FastE2605.fastE2605Coeff1D 2529 = (30:ℤ) := by decide +kernel
theorem elliptic_coeff_2529 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2529 = (30:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2529 (by decide)]
  exact coeff_2529
#print axioms elliptic_coeff_2529

theorem coeff_2533 : GPT6FastE2605.fastE2605Coeff1D 2533 = (-28:ℤ) := by decide +kernel
theorem elliptic_coeff_2533 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2533 = (-28:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2533 (by decide)]
  exact coeff_2533
#print axioms elliptic_coeff_2533

theorem coeff_2537 : GPT6FastE2605.fastE2605Coeff1D 2537 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_2537 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2537 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2537 (by decide)]
  exact coeff_2537
#print axioms elliptic_coeff_2537

theorem coeff_2541 : GPT6FastE2605.fastE2605Coeff1D 2541 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_2541 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2541 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2541 (by decide)]
  exact coeff_2541
#print axioms elliptic_coeff_2541

theorem coeff_2549 : GPT6FastE2605.fastE2605Coeff1D 2549 = (-14:ℤ) := by decide +kernel
theorem elliptic_coeff_2549 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2549 = (-14:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2549 (by decide)]
  exact coeff_2549
#print axioms elliptic_coeff_2549

theorem coeff_2553 : GPT6FastE2605.fastE2605Coeff1D 2553 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_2553 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2553 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2553 (by decide)]
  exact coeff_2553
#print axioms elliptic_coeff_2553

theorem coeff_2557 : GPT6FastE2605.fastE2605Coeff1D 2557 = (-42:ℤ) := by decide +kernel
theorem elliptic_coeff_2557 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2557 = (-42:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2557 (by decide)]
  exact coeff_2557
#print axioms elliptic_coeff_2557

theorem coeff_2561 : GPT6FastE2605.fastE2605Coeff1D 2561 = (-12:ℤ) := by decide +kernel
theorem elliptic_coeff_2561 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2561 = (-12:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2561 (by decide)]
  exact coeff_2561
#print axioms elliptic_coeff_2561

theorem coeff_2569 : GPT6FastE2605.fastE2605Coeff1D 2569 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_2569 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2569 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2569 (by decide)]
  exact coeff_2569
#print axioms elliptic_coeff_2569

theorem coeff_2573 : GPT6FastE2605.fastE2605Coeff1D 2573 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_2573 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2573 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2573 (by decide)]
  exact coeff_2573
#print axioms elliptic_coeff_2573

theorem coeff_2577 : GPT6FastE2605.fastE2605Coeff1D 2577 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_2577 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2577 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2577 (by decide)]
  exact coeff_2577
#print axioms elliptic_coeff_2577

theorem coeff_2581 : GPT6FastE2605.fastE2605Coeff1D 2581 = (100:ℤ) := by decide +kernel
theorem elliptic_coeff_2581 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2581 = (100:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2581 (by decide)]
  exact coeff_2581
#print axioms elliptic_coeff_2581

theorem coeff_2589 : GPT6FastE2605.fastE2605Coeff1D 2589 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_2589 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2589 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2589 (by decide)]
  exact coeff_2589
#print axioms elliptic_coeff_2589

theorem coeff_2593 : GPT6FastE2605.fastE2605Coeff1D 2593 = (34:ℤ) := by decide +kernel
theorem elliptic_coeff_2593 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2593 = (34:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2593 (by decide)]
  exact coeff_2593
#print axioms elliptic_coeff_2593

theorem coeff_2597 : GPT6FastE2605.fastE2605Coeff1D 2597 = (98:ℤ) := by decide +kernel
theorem elliptic_coeff_2597 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2597 = (98:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2597 (by decide)]
  exact coeff_2597
#print axioms elliptic_coeff_2597

end GPT6Coeff5000
