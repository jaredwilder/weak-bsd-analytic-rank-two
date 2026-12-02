import LinearTailMonotone
import Mathlib
/-!
SOLVE 5000-term hard-close certificate: single finite rational 128-step
power check and one denominator comparison yield a mathematically
rigorous upper bound on the ENTIRE infinite tail of the ACTUAL E2605
heat Fourier series. General for every q∈[0,1), B>=0, d>=0.

N=5001 = 39*128+9. 128th-power integer certificates are ~40x
cheaper than computing q^5001 separately at every analytic node.
No logs, floats, native_decide, or unproved coefficient tables.
-/
namespace GPT6HardClose
open GPT6FastHarness
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

theorem block128_39_tail5000_upper
    (r:ℝ) (b d:ℕ)
    (hr:0≤r) (hr1:r<1)
    (hBlock: r^128 ≤ (b:ℝ)/1000000000000)
    (hInv: 1/(1-r) ≤ (d:ℝ)) :
    GPT6FastHarness.linearTail r 5001 ≤
      6 * ((b:ℝ)/1000000000000)^39 * (5001*(d:ℝ) + (d:ℝ)^2) := by
  have hdpos : 0 < 1-r := by linarith
  have hPowBlock : (r^128)^39 ≤ ((b:ℝ)/1000000000000)^39 :=
    pow_le_pow_left₀ (pow_nonneg hr 128) hBlock 39
  have hPow9 : r^9 ≤ 1 := pow_le_one₀ hr hr1.le
  have hPow5001 : r^5001 ≤ ((b:ℝ)/1000000000000)^39 := by
    calc
      r^5001 = (r^128)^39 * r^9 := by
        rw [←pow_mul, ←pow_add]
      _ ≤ ((b:ℝ)/1000000000000)^39*1 :=
        mul_le_mul hPowBlock hPow9 (pow_nonneg hr 9)
          (by positivity)
      _ = ((b:ℝ)/1000000000000)^39 := by ring
  have hPartA : (5001:ℝ)/(1-r) ≤ 5001*(d:ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hInv (by norm_num : (0:ℝ)≤5001)
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using hh
  have hPartB : r/(1-r)^2 ≤ (d:ℝ)^2 := by
    have hfirst : r/(1-r)^2 ≤ 1/(1-r)^2 :=
      div_le_div_of_nonneg_right hr1.le (pow_nonneg hdpos.le 2)
    have hsecond : 1/(1-r)^2 = (1/(1-r))^2 := by rw [div_pow]; norm_num
    have hh : (1/(1-r))^2 ≤ (d:ℝ)^2 :=
      pow_le_pow_left₀ (by positivity) hInv 2
    exact hfirst.trans (hsecond.le.trans hh)
  have hInsideNN : (0:ℝ) ≤ 5001/(1-r)+r/(1-r)^2 := by positivity
  have hInside : (5001:ℝ)/(1-r)+r/(1-r)^2 ≤
      5001*(d:ℝ)+(d:ℝ)^2 := add_le_add hPartA hPartB
  unfold GPT6FastHarness.linearTail
  gcongr
  exact hPartA

#print axioms block128_39_tail5000_upper
end GPT6HardClose
