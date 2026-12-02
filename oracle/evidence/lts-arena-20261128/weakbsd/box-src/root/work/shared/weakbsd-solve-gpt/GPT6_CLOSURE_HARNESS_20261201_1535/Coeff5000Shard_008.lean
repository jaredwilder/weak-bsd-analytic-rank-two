import E2605FastOneDimAllCoefficients
/-! E2605 actual coefficient batch 1001..5000; shard 008.
All suggested integer values from independent untrusted CSV; each
is VERIFIED by Lean kernel reduction of the 1D Gaussian evaluator.
NO native_decide, no external proof assumptions. -/
namespace GPT6Coeff5000
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem coeff_1801 : GPT6FastE2605.fastE2605Coeff1D 1801 = (-70:ℤ) := by decide +kernel
theorem elliptic_coeff_1801 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1801 = (-70:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1801 (by decide)]
  exact coeff_1801
#print axioms elliptic_coeff_1801

theorem coeff_1809 : GPT6FastE2605.fastE2605Coeff1D 1809 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1809 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1809 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1809 (by decide)]
  exact coeff_1809
#print axioms elliptic_coeff_1809

theorem coeff_1813 : GPT6FastE2605.fastE2605Coeff1D 1813 = (-14:ℤ) := by decide +kernel
theorem elliptic_coeff_1813 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1813 = (-14:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1813 (by decide)]
  exact coeff_1813
#print axioms elliptic_coeff_1813

theorem coeff_1817 : GPT6FastE2605.fastE2605Coeff1D 1817 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1817 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1817 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1817 (by decide)]
  exact coeff_1817
#print axioms elliptic_coeff_1817

theorem coeff_1821 : GPT6FastE2605.fastE2605Coeff1D 1821 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1821 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1821 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1821 (by decide)]
  exact coeff_1821
#print axioms elliptic_coeff_1821

theorem coeff_1829 : GPT6FastE2605.fastE2605Coeff1D 1829 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1829 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1829 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1829 (by decide)]
  exact coeff_1829
#print axioms elliptic_coeff_1829

theorem coeff_1833 : GPT6FastE2605.fastE2605Coeff1D 1833 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1833 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1833 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1833 (by decide)]
  exact coeff_1833
#print axioms elliptic_coeff_1833

theorem coeff_1837 : GPT6FastE2605.fastE2605Coeff1D 1837 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1837 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1837 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1837 (by decide)]
  exact coeff_1837
#print axioms elliptic_coeff_1837

theorem coeff_1841 : GPT6FastE2605.fastE2605Coeff1D 1841 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1841 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1841 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1841 (by decide)]
  exact coeff_1841
#print axioms elliptic_coeff_1841

theorem coeff_1849 : GPT6FastE2605.fastE2605Coeff1D 1849 = (-43:ℤ) := by decide +kernel
theorem elliptic_coeff_1849 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1849 = (-43:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1849 (by decide)]
  exact coeff_1849
#print axioms elliptic_coeff_1849

theorem coeff_1853 : GPT6FastE2605.fastE2605Coeff1D 1853 = (-12:ℤ) := by decide +kernel
theorem elliptic_coeff_1853 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1853 = (-12:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1853 (by decide)]
  exact coeff_1853
#print axioms elliptic_coeff_1853

theorem coeff_1857 : GPT6FastE2605.fastE2605Coeff1D 1857 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1857 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1857 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1857 (by decide)]
  exact coeff_1857
#print axioms elliptic_coeff_1857

theorem coeff_1861 : GPT6FastE2605.fastE2605Coeff1D 1861 = (-62:ℤ) := by decide +kernel
theorem elliptic_coeff_1861 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1861 = (-62:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1861 (by decide)]
  exact coeff_1861
#print axioms elliptic_coeff_1861

theorem coeff_1869 : GPT6FastE2605.fastE2605Coeff1D 1869 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1869 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1869 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1869 (by decide)]
  exact coeff_1869
#print axioms elliptic_coeff_1869

theorem coeff_1873 : GPT6FastE2605.fastE2605Coeff1D 1873 = (-66:ℤ) := by decide +kernel
theorem elliptic_coeff_1873 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1873 = (-66:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1873 (by decide)]
  exact coeff_1873
#print axioms elliptic_coeff_1873

theorem coeff_1877 : GPT6FastE2605.fastE2605Coeff1D 1877 = (-82:ℤ) := by decide +kernel
theorem elliptic_coeff_1877 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1877 = (-82:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1877 (by decide)]
  exact coeff_1877
#print axioms elliptic_coeff_1877

theorem coeff_1881 : GPT6FastE2605.fastE2605Coeff1D 1881 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1881 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1881 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1881 (by decide)]
  exact coeff_1881
#print axioms elliptic_coeff_1881

theorem coeff_1889 : GPT6FastE2605.fastE2605Coeff1D 1889 = (-34:ℤ) := by decide +kernel
theorem elliptic_coeff_1889 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1889 = (-34:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1889 (by decide)]
  exact coeff_1889
#print axioms elliptic_coeff_1889

theorem coeff_1893 : GPT6FastE2605.fastE2605Coeff1D 1893 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1893 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1893 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1893 (by decide)]
  exact coeff_1893
#print axioms elliptic_coeff_1893

theorem coeff_1897 : GPT6FastE2605.fastE2605Coeff1D 1897 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1897 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1897 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1897 (by decide)]
  exact coeff_1897
#print axioms elliptic_coeff_1897

end GPT6Coeff5000
