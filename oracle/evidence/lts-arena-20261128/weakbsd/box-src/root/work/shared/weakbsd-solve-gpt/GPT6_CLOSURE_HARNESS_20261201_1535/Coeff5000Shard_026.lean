import E2605FastOneDimAllCoefficients
/-! E2605 actual coefficient batch 1001..5000; shard 026.
All suggested integer values from independent untrusted CSV; each
is VERIFIED by Lean kernel reduction of the 1D Gaussian evaluator.
NO native_decide, no external proof assumptions. -/
namespace GPT6Coeff5000
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem coeff_3601 : GPT6FastE2605.fastE2605Coeff1D 3601 = (108:ℤ) := by decide +kernel
theorem elliptic_coeff_3601 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3601 = (108:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3601 (by decide)]
  exact coeff_3601
#print axioms elliptic_coeff_3601

theorem coeff_3609 : GPT6FastE2605.fastE2605Coeff1D 3609 = (6:ℤ) := by decide +kernel
theorem elliptic_coeff_3609 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3609 = (6:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3609 (by decide)]
  exact coeff_3609
#print axioms elliptic_coeff_3609

theorem coeff_3613 : GPT6FastE2605.fastE2605Coeff1D 3613 = (86:ℤ) := by decide +kernel
theorem elliptic_coeff_3613 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3613 = (86:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3613 (by decide)]
  exact coeff_3613
#print axioms elliptic_coeff_3613

theorem coeff_3617 : GPT6FastE2605.fastE2605Coeff1D 3617 = (82:ℤ) := by decide +kernel
theorem elliptic_coeff_3617 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3617 = (82:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3617 (by decide)]
  exact coeff_3617
#print axioms elliptic_coeff_3617

theorem coeff_3621 : GPT6FastE2605.fastE2605Coeff1D 3621 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_3621 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3621 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3621 (by decide)]
  exact coeff_3621
#print axioms elliptic_coeff_3621

theorem coeff_3629 : GPT6FastE2605.fastE2605Coeff1D 3629 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_3629 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3629 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3629 (by decide)]
  exact coeff_3629
#print axioms elliptic_coeff_3629

theorem coeff_3633 : GPT6FastE2605.fastE2605Coeff1D 3633 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_3633 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3633 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3633 (by decide)]
  exact coeff_3633
#print axioms elliptic_coeff_3633

theorem coeff_3637 : GPT6FastE2605.fastE2605Coeff1D 3637 = (-78:ℤ) := by decide +kernel
theorem elliptic_coeff_3637 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3637 = (-78:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3637 (by decide)]
  exact coeff_3637
#print axioms elliptic_coeff_3637

theorem coeff_3641 : GPT6FastE2605.fastE2605Coeff1D 3641 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_3641 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3641 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3641 (by decide)]
  exact coeff_3641
#print axioms elliptic_coeff_3641

theorem coeff_3649 : GPT6FastE2605.fastE2605Coeff1D 3649 = (100:ℤ) := by decide +kernel
theorem elliptic_coeff_3649 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3649 = (100:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3649 (by decide)]
  exact coeff_3649
#print axioms elliptic_coeff_3649

theorem coeff_3653 : GPT6FastE2605.fastE2605Coeff1D 3653 = (60:ℤ) := by decide +kernel
theorem elliptic_coeff_3653 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3653 = (60:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3653 (by decide)]
  exact coeff_3653
#print axioms elliptic_coeff_3653

theorem coeff_3657 : GPT6FastE2605.fastE2605Coeff1D 3657 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_3657 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3657 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3657 (by decide)]
  exact coeff_3657
#print axioms elliptic_coeff_3657

theorem coeff_3661 : GPT6FastE2605.fastE2605Coeff1D 3661 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_3661 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3661 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3661 (by decide)]
  exact coeff_3661
#print axioms elliptic_coeff_3661

theorem coeff_3669 : GPT6FastE2605.fastE2605Coeff1D 3669 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_3669 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3669 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3669 (by decide)]
  exact coeff_3669
#print axioms elliptic_coeff_3669

theorem coeff_3673 : GPT6FastE2605.fastE2605Coeff1D 3673 = (-74:ℤ) := by decide +kernel
theorem elliptic_coeff_3673 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3673 = (-74:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3673 (by decide)]
  exact coeff_3673
#print axioms elliptic_coeff_3673

theorem coeff_3677 : GPT6FastE2605.fastE2605Coeff1D 3677 = (118:ℤ) := by decide +kernel
theorem elliptic_coeff_3677 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3677 = (118:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3677 (by decide)]
  exact coeff_3677
#print axioms elliptic_coeff_3677

theorem coeff_3681 : GPT6FastE2605.fastE2605Coeff1D 3681 = (-18:ℤ) := by decide +kernel
theorem elliptic_coeff_3681 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3681 = (-18:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3681 (by decide)]
  exact coeff_3681
#print axioms elliptic_coeff_3681

theorem coeff_3689 : GPT6FastE2605.fastE2605Coeff1D 3689 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_3689 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3689 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3689 (by decide)]
  exact coeff_3689
#print axioms elliptic_coeff_3689

theorem coeff_3693 : GPT6FastE2605.fastE2605Coeff1D 3693 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_3693 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3693 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3693 (by decide)]
  exact coeff_3693
#print axioms elliptic_coeff_3693

theorem coeff_3697 : GPT6FastE2605.fastE2605Coeff1D 3697 = (-98:ℤ) := by decide +kernel
theorem elliptic_coeff_3697 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3697 = (-98:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3697 (by decide)]
  exact coeff_3697
#print axioms elliptic_coeff_3697

end GPT6Coeff5000
