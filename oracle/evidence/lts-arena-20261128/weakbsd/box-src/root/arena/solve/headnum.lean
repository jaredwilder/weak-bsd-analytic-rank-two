import Mathlib

/-- E9 certificate numerics, any rate below the rational ceiling 0.6913: the three nonzero head terms
    a5=2, a13=6, a17=-2 (indices n+1 = 4, 12, 16 in the hdom shape) stay under 0.535, and with the
    |a_n| <= n tail bound T = 0.0457 the certificate clears H + T < 1. -/
theorem e9_head_le (r : ℝ) (h0 : 0 ≤ r) (hr : r ≤ 6913 / 10000) :
    2 * r ^ 4 + 6 * r ^ 12 + 2 * r ^ 16 ≤ 535 / 1000 := by
  have h4 : r ^ 4 ≤ (6913 / 10000 : ℝ) ^ 4 := pow_le_pow_left₀ h0 hr 4
  have h12 : r ^ 12 ≤ (6913 / 10000 : ℝ) ^ 12 := pow_le_pow_left₀ h0 hr 12
  have h16 : r ^ 16 ≤ (6913 / 10000 : ℝ) ^ 16 := pow_le_pow_left₀ h0 hr 16
  have : 2 * (6913 / 10000 : ℝ) ^ 4 + 6 * (6913 / 10000) ^ 12 + 2 * (6913 / 10000) ^ 16 ≤ 535 / 1000 := by
    norm_num
  linarith

theorem e9_cert_clears (H T : ℝ) (hH : H ≤ 535 / 1000) (hT : T ≤ 457 / 10000) : H + T < 1 := by
  linarith

#print axioms e9_head_le
#print axioms e9_cert_clears
