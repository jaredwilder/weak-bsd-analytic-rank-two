import E2605FastOneDimAllCoefficients
/-! E2605 actual coefficient batch 1001..5000; shard 018.
All suggested integer values from independent untrusted CSV; each
is VERIFIED by Lean kernel reduction of the 1D Gaussian evaluator.
NO native_decide, no external proof assumptions. -/
namespace GPT6Coeff5000
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem coeff_2801 : GPT6FastE2605.fastE2605Coeff1D 2801 = (98:ℤ) := by decide +kernel
theorem elliptic_coeff_2801 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2801 = (98:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2801 (by decide)]
  exact coeff_2801
#print axioms elliptic_coeff_2801

theorem coeff_2809 : GPT6FastE2605.fastE2605Coeff1D 2809 = (143:ℤ) := by decide +kernel
theorem elliptic_coeff_2809 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2809 = (143:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2809 (by decide)]
  exact coeff_2809
#print axioms elliptic_coeff_2809

theorem coeff_2813 : GPT6FastE2605.fastE2605Coeff1D 2813 = (180:ℤ) := by decide +kernel
theorem elliptic_coeff_2813 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2813 = (180:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2813 (by decide)]
  exact coeff_2813
#print axioms elliptic_coeff_2813

theorem coeff_2817 : GPT6FastE2605.fastE2605Coeff1D 2817 = (78:ℤ) := by decide +kernel
theorem elliptic_coeff_2817 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2817 = (78:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2817 (by decide)]
  exact coeff_2817
#print axioms elliptic_coeff_2817

theorem coeff_2821 : GPT6FastE2605.fastE2605Coeff1D 2821 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_2821 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2821 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2821 (by decide)]
  exact coeff_2821
#print axioms elliptic_coeff_2821

theorem coeff_2829 : GPT6FastE2605.fastE2605Coeff1D 2829 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_2829 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2829 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2829 (by decide)]
  exact coeff_2829
#print axioms elliptic_coeff_2829

theorem coeff_2833 : GPT6FastE2605.fastE2605Coeff1D 2833 = (46:ℤ) := by decide +kernel
theorem elliptic_coeff_2833 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2833 = (46:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2833 (by decide)]
  exact coeff_2833
#print axioms elliptic_coeff_2833

theorem coeff_2837 : GPT6FastE2605.fastE2605Coeff1D 2837 = (82:ℤ) := by decide +kernel
theorem elliptic_coeff_2837 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2837 = (82:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2837 (by decide)]
  exact coeff_2837
#print axioms elliptic_coeff_2837

theorem coeff_2841 : GPT6FastE2605.fastE2605Coeff1D 2841 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_2841 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2841 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2841 (by decide)]
  exact coeff_2841
#print axioms elliptic_coeff_2841

theorem coeff_2849 : GPT6FastE2605.fastE2605Coeff1D 2849 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_2849 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2849 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2849 (by decide)]
  exact coeff_2849
#print axioms elliptic_coeff_2849

theorem coeff_2853 : GPT6FastE2605.fastE2605Coeff1D 2853 = (66:ℤ) := by decide +kernel
theorem elliptic_coeff_2853 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2853 = (66:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2853 (by decide)]
  exact coeff_2853
#print axioms elliptic_coeff_2853

theorem coeff_2857 : GPT6FastE2605.fastE2605Coeff1D 2857 = (-102:ℤ) := by decide +kernel
theorem elliptic_coeff_2857 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2857 = (-102:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2857 (by decide)]
  exact coeff_2857
#print axioms elliptic_coeff_2857

theorem coeff_2861 : GPT6FastE2605.fastE2605Coeff1D 2861 = (38:ℤ) := by decide +kernel
theorem elliptic_coeff_2861 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2861 = (38:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2861 (by decide)]
  exact coeff_2861
#print axioms elliptic_coeff_2861

theorem coeff_2869 : GPT6FastE2605.fastE2605Coeff1D 2869 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_2869 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2869 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2869 (by decide)]
  exact coeff_2869
#print axioms elliptic_coeff_2869

theorem coeff_2873 : GPT6FastE2605.fastE2605Coeff1D 2873 = (46:ℤ) := by decide +kernel
theorem elliptic_coeff_2873 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2873 = (46:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2873 (by decide)]
  exact coeff_2873
#print axioms elliptic_coeff_2873

theorem coeff_2877 : GPT6FastE2605.fastE2605Coeff1D 2877 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_2877 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2877 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2877 (by decide)]
  exact coeff_2877
#print axioms elliptic_coeff_2877

theorem coeff_2881 : GPT6FastE2605.fastE2605Coeff1D 2881 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_2881 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2881 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2881 (by decide)]
  exact coeff_2881
#print axioms elliptic_coeff_2881

theorem coeff_2889 : GPT6FastE2605.fastE2605Coeff1D 2889 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_2889 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2889 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2889 (by decide)]
  exact coeff_2889
#print axioms elliptic_coeff_2889

theorem coeff_2893 : GPT6FastE2605.fastE2605Coeff1D 2893 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_2893 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2893 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2893 (by decide)]
  exact coeff_2893
#print axioms elliptic_coeff_2893

theorem coeff_2897 : GPT6FastE2605.fastE2605Coeff1D 2897 = (-62:ℤ) := by decide +kernel
theorem elliptic_coeff_2897 : (FearlessSquarefreeAnalytic.W 2605).LFunction 2897 = (-62:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 2897 (by decide)]
  exact coeff_2897
#print axioms elliptic_coeff_2897

end GPT6Coeff5000
