import E2605FastOneDimAllCoefficients
/-! E2605 actual coefficient batch 1001..5000; shard 006.
All suggested integer values from independent untrusted CSV; each
is VERIFIED by Lean kernel reduction of the 1D Gaussian evaluator.
NO native_decide, no external proof assumptions. -/
namespace GPT6Coeff5000
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem coeff_1601 : GPT6FastE2605.fastE2605Coeff1D 1601 = (-2:ℤ) := by decide +kernel
theorem elliptic_coeff_1601 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1601 = (-2:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1601 (by decide)]
  exact coeff_1601
#print axioms elliptic_coeff_1601

theorem coeff_1609 : GPT6FastE2605.fastE2605Coeff1D 1609 = (6:ℤ) := by decide +kernel
theorem elliptic_coeff_1609 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1609 = (6:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1609 (by decide)]
  exact coeff_1609
#print axioms elliptic_coeff_1609

theorem coeff_1613 : GPT6FastE2605.fastE2605Coeff1D 1613 = (26:ℤ) := by decide +kernel
theorem elliptic_coeff_1613 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1613 = (26:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1613 (by decide)]
  exact coeff_1613
#print axioms elliptic_coeff_1613

theorem coeff_1617 : GPT6FastE2605.fastE2605Coeff1D 1617 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1617 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1617 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1617 (by decide)]
  exact coeff_1617
#print axioms elliptic_coeff_1617

theorem coeff_1621 : GPT6FastE2605.fastE2605Coeff1D 1621 = (78:ℤ) := by decide +kernel
theorem elliptic_coeff_1621 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1621 = (78:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1621 (by decide)]
  exact coeff_1621
#print axioms elliptic_coeff_1621

theorem coeff_1629 : GPT6FastE2605.fastE2605Coeff1D 1629 = (-54:ℤ) := by decide +kernel
theorem elliptic_coeff_1629 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1629 = (-54:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1629 (by decide)]
  exact coeff_1629
#print axioms elliptic_coeff_1629

theorem coeff_1633 : GPT6FastE2605.fastE2605Coeff1D 1633 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1633 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1633 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1633 (by decide)]
  exact coeff_1633
#print axioms elliptic_coeff_1633

theorem coeff_1637 : GPT6FastE2605.fastE2605Coeff1D 1637 = (-62:ℤ) := by decide +kernel
theorem elliptic_coeff_1637 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1637 = (-62:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1637 (by decide)]
  exact coeff_1637
#print axioms elliptic_coeff_1637

theorem coeff_1641 : GPT6FastE2605.fastE2605Coeff1D 1641 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1641 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1641 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1641 (by decide)]
  exact coeff_1641
#print axioms elliptic_coeff_1641

theorem coeff_1649 : GPT6FastE2605.fastE2605Coeff1D 1649 = (-36:ℤ) := by decide +kernel
theorem elliptic_coeff_1649 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1649 = (-36:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1649 (by decide)]
  exact coeff_1649
#print axioms elliptic_coeff_1649

theorem coeff_1653 : GPT6FastE2605.fastE2605Coeff1D 1653 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1653 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1653 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1653 (by decide)]
  exact coeff_1653
#print axioms elliptic_coeff_1653

theorem coeff_1657 : GPT6FastE2605.fastE2605Coeff1D 1657 = (38:ℤ) := by decide +kernel
theorem elliptic_coeff_1657 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1657 = (38:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1657 (by decide)]
  exact coeff_1657
#print axioms elliptic_coeff_1657

theorem coeff_1661 : GPT6FastE2605.fastE2605Coeff1D 1661 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1661 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1661 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1661 (by decide)]
  exact coeff_1661
#print axioms elliptic_coeff_1661

theorem coeff_1669 : GPT6FastE2605.fastE2605Coeff1D 1669 = (30:ℤ) := by decide +kernel
theorem elliptic_coeff_1669 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1669 = (30:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1669 (by decide)]
  exact coeff_1669
#print axioms elliptic_coeff_1669

theorem coeff_1673 : GPT6FastE2605.fastE2605Coeff1D 1673 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1673 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1673 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1673 (by decide)]
  exact coeff_1673
#print axioms elliptic_coeff_1673

theorem coeff_1677 : GPT6FastE2605.fastE2605Coeff1D 1677 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1677 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1677 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1677 (by decide)]
  exact coeff_1677
#print axioms elliptic_coeff_1677

theorem coeff_1681 : GPT6FastE2605.fastE2605Coeff1D 1681 = (59:ℤ) := by decide +kernel
theorem elliptic_coeff_1681 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1681 = (59:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1681 (by decide)]
  exact coeff_1681
#print axioms elliptic_coeff_1681

theorem coeff_1689 : GPT6FastE2605.fastE2605Coeff1D 1689 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1689 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1689 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1689 (by decide)]
  exact coeff_1689
#print axioms elliptic_coeff_1689

theorem coeff_1693 : GPT6FastE2605.fastE2605Coeff1D 1693 = (74:ℤ) := by decide +kernel
theorem elliptic_coeff_1693 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1693 = (74:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1693 (by decide)]
  exact coeff_1693
#print axioms elliptic_coeff_1693

theorem coeff_1697 : GPT6FastE2605.fastE2605Coeff1D 1697 = (82:ℤ) := by decide +kernel
theorem elliptic_coeff_1697 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1697 = (82:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1697 (by decide)]
  exact coeff_1697
#print axioms elliptic_coeff_1697

end GPT6Coeff5000
