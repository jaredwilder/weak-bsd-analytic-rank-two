import Mathlib
set_option maxHeartbeats 10000000
set_option maxRecDepth 10000
example : (1152:ℝ)*2350^4 < ((689:ℝ)/564)^192 := by
  have hNat : (1152:ℕ)*2350^4 * 564^192 < 689^192 := by decide
  have hReal : (1152:ℝ)*2350^4*564^192 < (689:ℝ)^192 := by exact_mod_cast hNat
  rw [div_pow]
  apply (lt_div_iff₀ (by positivity)).mpr
  simpa only [mul_assoc] using hReal
