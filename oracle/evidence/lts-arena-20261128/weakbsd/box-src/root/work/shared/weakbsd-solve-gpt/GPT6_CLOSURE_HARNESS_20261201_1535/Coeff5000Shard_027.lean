import E2605FastOneDimAllCoefficients
/-! E2605 actual coefficient batch 1001..5000; shard 027.
All suggested integer values from independent untrusted CSV; each
is VERIFIED by Lean kernel reduction of the 1D Gaussian evaluator.
NO native_decide, no external proof assumptions. -/
namespace GPT6Coeff5000
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem coeff_3701 : GPT6FastE2605.fastE2605Coeff1D 3701 = (-110:ℤ) := by decide +kernel
theorem elliptic_coeff_3701 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3701 = (-110:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3701 (by decide)]
  exact coeff_3701
#print axioms elliptic_coeff_3701

theorem coeff_3709 : GPT6FastE2605.fastE2605Coeff1D 3709 = (-106:ℤ) := by decide +kernel
theorem elliptic_coeff_3709 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3709 = (-106:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3709 (by decide)]
  exact coeff_3709
#print axioms elliptic_coeff_3709

theorem coeff_3713 : GPT6FastE2605.fastE2605Coeff1D 3713 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_3713 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3713 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3713 (by decide)]
  exact coeff_3713
#print axioms elliptic_coeff_3713

theorem coeff_3717 : GPT6FastE2605.fastE2605Coeff1D 3717 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_3717 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3717 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3717 (by decide)]
  exact coeff_3717
#print axioms elliptic_coeff_3717

theorem coeff_3721 : GPT6FastE2605.fastE2605Coeff1D 3721 = (39:ℤ) := by decide +kernel
theorem elliptic_coeff_3721 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3721 = (39:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3721 (by decide)]
  exact coeff_3721
#print axioms elliptic_coeff_3721

theorem coeff_3729 : GPT6FastE2605.fastE2605Coeff1D 3729 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_3729 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3729 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3729 (by decide)]
  exact coeff_3729
#print axioms elliptic_coeff_3729

theorem coeff_3733 : GPT6FastE2605.fastE2605Coeff1D 3733 = (-114:ℤ) := by decide +kernel
theorem elliptic_coeff_3733 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3733 = (-114:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3733 (by decide)]
  exact coeff_3733
#print axioms elliptic_coeff_3733

theorem coeff_3737 : GPT6FastE2605.fastE2605Coeff1D 3737 = (-4:ℤ) := by decide +kernel
theorem elliptic_coeff_3737 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3737 = (-4:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3737 (by decide)]
  exact coeff_3737
#print axioms elliptic_coeff_3737

theorem coeff_3741 : GPT6FastE2605.fastE2605Coeff1D 3741 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_3741 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3741 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3741 (by decide)]
  exact coeff_3741
#print axioms elliptic_coeff_3741

theorem coeff_3749 : GPT6FastE2605.fastE2605Coeff1D 3749 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_3749 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3749 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3749 (by decide)]
  exact coeff_3749
#print axioms elliptic_coeff_3749

theorem coeff_3753 : GPT6FastE2605.fastE2605Coeff1D 3753 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_3753 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3753 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3753 (by decide)]
  exact coeff_3753
#print axioms elliptic_coeff_3753

theorem coeff_3757 : GPT6FastE2605.fastE2605Coeff1D 3757 = (78:ℤ) := by decide +kernel
theorem elliptic_coeff_3757 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3757 = (78:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3757 (by decide)]
  exact coeff_3757
#print axioms elliptic_coeff_3757

theorem coeff_3761 : GPT6FastE2605.fastE2605Coeff1D 3761 = (50:ℤ) := by decide +kernel
theorem elliptic_coeff_3761 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3761 = (50:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3761 (by decide)]
  exact coeff_3761
#print axioms elliptic_coeff_3761

theorem coeff_3769 : GPT6FastE2605.fastE2605Coeff1D 3769 = (-26:ℤ) := by decide +kernel
theorem elliptic_coeff_3769 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3769 = (-26:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3769 (by decide)]
  exact coeff_3769
#print axioms elliptic_coeff_3769

theorem coeff_3773 : GPT6FastE2605.fastE2605Coeff1D 3773 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_3773 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3773 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3773 (by decide)]
  exact coeff_3773
#print axioms elliptic_coeff_3773

theorem coeff_3777 : GPT6FastE2605.fastE2605Coeff1D 3777 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_3777 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3777 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3777 (by decide)]
  exact coeff_3777
#print axioms elliptic_coeff_3777

theorem coeff_3781 : GPT6FastE2605.fastE2605Coeff1D 3781 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_3781 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3781 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3781 (by decide)]
  exact coeff_3781
#print axioms elliptic_coeff_3781

theorem coeff_3789 : GPT6FastE2605.fastE2605Coeff1D 3789 = (-90:ℤ) := by decide +kernel
theorem elliptic_coeff_3789 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3789 = (-90:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3789 (by decide)]
  exact coeff_3789
#print axioms elliptic_coeff_3789

theorem coeff_3793 : GPT6FastE2605.fastE2605Coeff1D 3793 = (66:ℤ) := by decide +kernel
theorem elliptic_coeff_3793 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3793 = (66:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3793 (by decide)]
  exact coeff_3793
#print axioms elliptic_coeff_3793

theorem coeff_3797 : GPT6FastE2605.fastE2605Coeff1D 3797 = (-82:ℤ) := by decide +kernel
theorem elliptic_coeff_3797 : (FearlessSquarefreeAnalytic.W 2605).LFunction 3797 = (-82:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 3797 (by decide)]
  exact coeff_3797
#print axioms elliptic_coeff_3797

end GPT6Coeff5000
