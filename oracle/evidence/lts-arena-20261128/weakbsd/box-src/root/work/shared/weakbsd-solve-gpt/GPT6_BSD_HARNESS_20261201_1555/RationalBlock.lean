import Mathlib
/-! Fast block-power rational arithmetic, external numeric values are independently proved. -/
set_option maxHeartbeats 0
example : ((999574:ℚ)/1000000)^1024 ≤ (13/20:ℚ) := by decide +kernel
example : ((999574:ℝ)/1000000)^1024 ≤ (13/20:ℝ) := by
  have hh : ((999574:ℚ)/1000000)^1024 ≤ (13/20:ℚ) := by decide +kernel
  exact_mod_cast hh
