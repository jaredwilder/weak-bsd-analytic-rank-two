import E2605FastOneDimAllCoefficients
/-! E2605 actual coefficient batch 1001..5000; shard 017.
All suggested integer values from independent untrusted CSV; each
is VERIFIED by Lean kernel reduction of the 1D Gaussian evaluator.
NO native_decide, no external proof assumptions. -/
namespace GPT6Coeff5000
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem coeff_2701 : GPT6FastE2605.fastE2605Coeff1D 2701 = (-12:ℤ) := by decide +kernel
theorem elliptic_coeff_2701 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2701 = (-12:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2701 (by decide)]
  exact coeff_2701
#print axioms elliptic_coeff_2701

theorem coeff_2709 : GPT6FastE2605.fastE2605Coeff1D 2709 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_2709 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2709 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2709 (by decide)]
  exact coeff_2709
#print axioms elliptic_coeff_2709

theorem coeff_2713 : GPT6FastE2605.fastE2605Coeff1D 2713 = (-6:ℤ) := by decide +kernel
theorem elliptic_coeff_2713 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2713 = (-6:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2713 (by decide)]
  exact coeff_2713
#print axioms elliptic_coeff_2713

theorem coeff_2717 : GPT6FastE2605.fastE2605Coeff1D 2717 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_2717 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2717 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2717 (by decide)]
  exact coeff_2717
#print axioms elliptic_coeff_2717

theorem coeff_2721 : GPT6FastE2605.fastE2605Coeff1D 2721 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_2721 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2721 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2721 (by decide)]
  exact coeff_2721
#print axioms elliptic_coeff_2721

theorem coeff_2729 : GPT6FastE2605.fastE2605Coeff1D 2729 = (10:ℤ) := by decide +kernel
theorem elliptic_coeff_2729 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2729 = (10:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2729 (by decide)]
  exact coeff_2729
#print axioms elliptic_coeff_2729

theorem coeff_2733 : GPT6FastE2605.fastE2605Coeff1D 2733 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_2733 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2733 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2733 (by decide)]
  exact coeff_2733
#print axioms elliptic_coeff_2733

theorem coeff_2737 : GPT6FastE2605.fastE2605Coeff1D 2737 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_2737 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2737 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2737 (by decide)]
  exact coeff_2737
#print axioms elliptic_coeff_2737

theorem coeff_2741 : GPT6FastE2605.fastE2605Coeff1D 2741 = (50:ℤ) := by decide +kernel
theorem elliptic_coeff_2741 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2741 = (50:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2741 (by decide)]
  exact coeff_2741
#print axioms elliptic_coeff_2741

theorem coeff_2749 : GPT6FastE2605.fastE2605Coeff1D 2749 = (86:ℤ) := by decide +kernel
theorem elliptic_coeff_2749 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2749 = (86:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2749 (by decide)]
  exact coeff_2749
#print axioms elliptic_coeff_2749

theorem coeff_2753 : GPT6FastE2605.fastE2605Coeff1D 2753 = (14:ℤ) := by decide +kernel
theorem elliptic_coeff_2753 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2753 = (14:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2753 (by decide)]
  exact coeff_2753
#print axioms elliptic_coeff_2753

theorem coeff_2757 : GPT6FastE2605.fastE2605Coeff1D 2757 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_2757 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2757 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2757 (by decide)]
  exact coeff_2757
#print axioms elliptic_coeff_2757

theorem coeff_2761 : GPT6FastE2605.fastE2605Coeff1D 2761 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_2761 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2761 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2761 (by decide)]
  exact coeff_2761
#print axioms elliptic_coeff_2761

theorem coeff_2769 : GPT6FastE2605.fastE2605Coeff1D 2769 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_2769 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2769 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2769 (by decide)]
  exact coeff_2769
#print axioms elliptic_coeff_2769

theorem coeff_2773 : GPT6FastE2605.fastE2605Coeff1D 2773 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_2773 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2773 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2773 (by decide)]
  exact coeff_2773
#print axioms elliptic_coeff_2773

theorem coeff_2777 : GPT6FastE2605.fastE2605Coeff1D 2777 = (58:ℤ) := by decide +kernel
theorem elliptic_coeff_2777 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2777 = (58:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2777 (by decide)]
  exact coeff_2777
#print axioms elliptic_coeff_2777

theorem coeff_2781 : GPT6FastE2605.fastE2605Coeff1D 2781 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_2781 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2781 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2781 (by decide)]
  exact coeff_2781
#print axioms elliptic_coeff_2781

theorem coeff_2789 : GPT6FastE2605.fastE2605Coeff1D 2789 = (34:ℤ) := by decide +kernel
theorem elliptic_coeff_2789 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2789 = (34:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2789 (by decide)]
  exact coeff_2789
#print axioms elliptic_coeff_2789

theorem coeff_2793 : GPT6FastE2605.fastE2605Coeff1D 2793 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_2793 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2793 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2793 (by decide)]
  exact coeff_2793
#print axioms elliptic_coeff_2793

theorem coeff_2797 : GPT6FastE2605.fastE2605Coeff1D 2797 = (102:ℤ) := by decide +kernel
theorem elliptic_coeff_2797 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2797 = (102:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2797 (by decide)]
  exact coeff_2797
#print axioms elliptic_coeff_2797

end GPT6Coeff5000
