import E2605FastOneDimAllCoefficients
/-! E2605 actual coefficient batch 1001..5000; shard 005.
All suggested integer values from independent untrusted CSV; each
is VERIFIED by Lean kernel reduction of the 1D Gaussian evaluator.
NO native_decide, no external proof assumptions. -/
namespace GPT6Coeff5000
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem coeff_1501 : GPT6FastE2605.fastE2605Coeff1D 1501 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1501 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1501 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1501 (by decide)]
  exact coeff_1501
#print axioms elliptic_coeff_1501

theorem coeff_1509 : GPT6FastE2605.fastE2605Coeff1D 1509 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1509 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1509 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1509 (by decide)]
  exact coeff_1509
#print axioms elliptic_coeff_1509

theorem coeff_1513 : GPT6FastE2605.fastE2605Coeff1D 1513 = (-20:ℤ) := by decide +kernel
theorem elliptic_coeff_1513 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1513 = (-20:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1513 (by decide)]
  exact coeff_1513
#print axioms elliptic_coeff_1513

theorem coeff_1517 : GPT6FastE2605.fastE2605Coeff1D 1517 = (-20:ℤ) := by decide +kernel
theorem elliptic_coeff_1517 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1517 = (-20:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1517 (by decide)]
  exact coeff_1517
#print axioms elliptic_coeff_1517

theorem coeff_1521 : GPT6FastE2605.fastE2605Coeff1D 1521 = (-69:ℤ) := by decide +kernel
theorem elliptic_coeff_1521 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1521 = (-69:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1521 (by decide)]
  exact coeff_1521
#print axioms elliptic_coeff_1521

theorem coeff_1529 : GPT6FastE2605.fastE2605Coeff1D 1529 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1529 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1529 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1529 (by decide)]
  exact coeff_1529
#print axioms elliptic_coeff_1529

theorem coeff_1533 : GPT6FastE2605.fastE2605Coeff1D 1533 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1533 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1533 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1533 (by decide)]
  exact coeff_1533
#print axioms elliptic_coeff_1533

theorem coeff_1537 : GPT6FastE2605.fastE2605Coeff1D 1537 = (140:ℤ) := by decide +kernel
theorem elliptic_coeff_1537 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1537 = (140:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1537 (by decide)]
  exact coeff_1537
#print axioms elliptic_coeff_1537

theorem coeff_1541 : GPT6FastE2605.fastE2605Coeff1D 1541 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1541 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1541 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1541 (by decide)]
  exact coeff_1541
#print axioms elliptic_coeff_1541

theorem coeff_1549 : GPT6FastE2605.fastE2605Coeff1D 1549 = (-70:ℤ) := by decide +kernel
theorem elliptic_coeff_1549 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1549 = (-70:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1549 (by decide)]
  exact coeff_1549
#print axioms elliptic_coeff_1549

theorem coeff_1553 : GPT6FastE2605.fastE2605Coeff1D 1553 = (46:ℤ) := by decide +kernel
theorem elliptic_coeff_1553 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1553 = (46:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1553 (by decide)]
  exact coeff_1553
#print axioms elliptic_coeff_1553

theorem coeff_1557 : GPT6FastE2605.fastE2605Coeff1D 1557 = (78:ℤ) := by decide +kernel
theorem elliptic_coeff_1557 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1557 = (78:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1557 (by decide)]
  exact coeff_1557
#print axioms elliptic_coeff_1557

theorem coeff_1561 : GPT6FastE2605.fastE2605Coeff1D 1561 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1561 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1561 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1561 (by decide)]
  exact coeff_1561
#print axioms elliptic_coeff_1561

theorem coeff_1569 : GPT6FastE2605.fastE2605Coeff1D 1569 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1569 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1569 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1569 (by decide)]
  exact coeff_1569
#print axioms elliptic_coeff_1569

theorem coeff_1573 : GPT6FastE2605.fastE2605Coeff1D 1573 = (66:ℤ) := by decide +kernel
theorem elliptic_coeff_1573 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1573 = (66:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1573 (by decide)]
  exact coeff_1573
#print axioms elliptic_coeff_1573

theorem coeff_1577 : GPT6FastE2605.fastE2605Coeff1D 1577 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1577 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1577 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1577 (by decide)]
  exact coeff_1577
#print axioms elliptic_coeff_1577

theorem coeff_1581 : GPT6FastE2605.fastE2605Coeff1D 1581 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1581 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1581 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1581 (by decide)]
  exact coeff_1581
#print axioms elliptic_coeff_1581

theorem coeff_1589 : GPT6FastE2605.fastE2605Coeff1D 1589 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1589 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1589 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1589 (by decide)]
  exact coeff_1589
#print axioms elliptic_coeff_1589

theorem coeff_1593 : GPT6FastE2605.fastE2605Coeff1D 1593 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1593 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1593 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1593 (by decide)]
  exact coeff_1593
#print axioms elliptic_coeff_1593

theorem coeff_1597 : GPT6FastE2605.fastE2605Coeff1D 1597 = (-42:ℤ) := by decide +kernel
theorem elliptic_coeff_1597 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1597 = (-42:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1597 (by decide)]
  exact coeff_1597
#print axioms elliptic_coeff_1597

end GPT6Coeff5000
