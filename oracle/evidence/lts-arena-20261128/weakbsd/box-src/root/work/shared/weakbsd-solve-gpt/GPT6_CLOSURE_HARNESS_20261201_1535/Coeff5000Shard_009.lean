import E2605FastOneDimAllCoefficients
/-! E2605 actual coefficient batch 1001..5000; shard 009.
All suggested integer values from independent untrusted CSV; each
is VERIFIED by Lean kernel reduction of the 1D Gaussian evaluator.
NO native_decide, no external proof assumptions. -/
namespace GPT6Coeff5000
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem coeff_1901 : GPT6FastE2605.fastE2605Coeff1D 1901 = (70:ℤ) := by decide +kernel
theorem elliptic_coeff_1901 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1901 = (70:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1901 (by decide)]
  exact coeff_1901
#print axioms elliptic_coeff_1901

theorem coeff_1909 : GPT6FastE2605.fastE2605Coeff1D 1909 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1909 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1909 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1909 (by decide)]
  exact coeff_1909
#print axioms elliptic_coeff_1909

theorem coeff_1913 : GPT6FastE2605.fastE2605Coeff1D 1913 = (-86:ℤ) := by decide +kernel
theorem elliptic_coeff_1913 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1913 = (-86:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1913 (by decide)]
  exact coeff_1913
#print axioms elliptic_coeff_1913

theorem coeff_1917 : GPT6FastE2605.fastE2605Coeff1D 1917 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1917 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1917 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1917 (by decide)]
  exact coeff_1917
#print axioms elliptic_coeff_1917

theorem coeff_1921 : GPT6FastE2605.fastE2605Coeff1D 1921 = (28:ℤ) := by decide +kernel
theorem elliptic_coeff_1921 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1921 = (28:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1921 (by decide)]
  exact coeff_1921
#print axioms elliptic_coeff_1921

theorem coeff_1929 : GPT6FastE2605.fastE2605Coeff1D 1929 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1929 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1929 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1929 (by decide)]
  exact coeff_1929
#print axioms elliptic_coeff_1929

theorem coeff_1933 : GPT6FastE2605.fastE2605Coeff1D 1933 = (26:ℤ) := by decide +kernel
theorem elliptic_coeff_1933 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1933 = (26:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1933 (by decide)]
  exact coeff_1933
#print axioms elliptic_coeff_1933

theorem coeff_1937 : GPT6FastE2605.fastE2605Coeff1D 1937 = (84:ℤ) := by decide +kernel
theorem elliptic_coeff_1937 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1937 = (84:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1937 (by decide)]
  exact coeff_1937
#print axioms elliptic_coeff_1937

theorem coeff_1941 : GPT6FastE2605.fastE2605Coeff1D 1941 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1941 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1941 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1941 (by decide)]
  exact coeff_1941
#print axioms elliptic_coeff_1941

theorem coeff_1949 : GPT6FastE2605.fastE2605Coeff1D 1949 = (-86:ℤ) := by decide +kernel
theorem elliptic_coeff_1949 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1949 = (-86:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1949 (by decide)]
  exact coeff_1949
#print axioms elliptic_coeff_1949

theorem coeff_1953 : GPT6FastE2605.fastE2605Coeff1D 1953 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1953 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1953 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1953 (by decide)]
  exact coeff_1953
#print axioms elliptic_coeff_1953

theorem coeff_1957 : GPT6FastE2605.fastE2605Coeff1D 1957 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1957 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1957 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1957 (by decide)]
  exact coeff_1957
#print axioms elliptic_coeff_1957

theorem coeff_1961 : GPT6FastE2605.fastE2605Coeff1D 1961 = (-28:ℤ) := by decide +kernel
theorem elliptic_coeff_1961 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1961 = (-28:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1961 (by decide)]
  exact coeff_1961
#print axioms elliptic_coeff_1961

theorem coeff_1969 : GPT6FastE2605.fastE2605Coeff1D 1969 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1969 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1969 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1969 (by decide)]
  exact coeff_1969
#print axioms elliptic_coeff_1969

theorem coeff_1973 : GPT6FastE2605.fastE2605Coeff1D 1973 = (46:ℤ) := by decide +kernel
theorem elliptic_coeff_1973 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1973 = (46:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1973 (by decide)]
  exact coeff_1973
#print axioms elliptic_coeff_1973

theorem coeff_1977 : GPT6FastE2605.fastE2605Coeff1D 1977 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1977 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1977 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1977 (by decide)]
  exact coeff_1977
#print axioms elliptic_coeff_1977

theorem coeff_1981 : GPT6FastE2605.fastE2605Coeff1D 1981 = (0:ℤ) := by decide +kernel
theorem elliptic_coeff_1981 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1981 = (0:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1981 (by decide)]
  exact coeff_1981
#print axioms elliptic_coeff_1981

theorem coeff_1989 : GPT6FastE2605.fastE2605Coeff1D 1989 = (36:ℤ) := by decide +kernel
theorem elliptic_coeff_1989 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1989 = (36:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1989 (by decide)]
  exact coeff_1989
#print axioms elliptic_coeff_1989

theorem coeff_1993 : GPT6FastE2605.fastE2605Coeff1D 1993 = (-86:ℤ) := by decide +kernel
theorem elliptic_coeff_1993 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1993 = (-86:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1993 (by decide)]
  exact coeff_1993
#print axioms elliptic_coeff_1993

theorem coeff_1997 : GPT6FastE2605.fastE2605Coeff1D 1997 = (-58:ℤ) := by decide +kernel
theorem elliptic_coeff_1997 : (FearlessSquarefreeAnalytic.W 2605).LFunction 1997 = (-58:ℤ) := by
  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate 1997 (by decide)]
  exact coeff_1997
#print axioms elliptic_coeff_1997

end GPT6Coeff5000
