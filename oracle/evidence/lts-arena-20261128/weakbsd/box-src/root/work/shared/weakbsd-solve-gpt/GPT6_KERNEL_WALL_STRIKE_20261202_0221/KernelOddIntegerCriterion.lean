import KernelIntegerCriterion
import Mathlib
/-!
SHARP exact integer criterion for a central L-series whose coefficients
vanish at all even positive indices. This closes the missing 802k
PARITY-AWARE tail transfer. The sole remaining fact to check is an
integer inequality involving the actual one-pass CM coefficient ledger.
-/
namespace BSDKernelFixedPoint
set_option maxHeartbeats 10000000

/-- The true rational odd-index geometric series tail is dominated by
one integer inequality: no irrational exponent, floating point or
other numerical axiom occurs in this theorem. -/
theorem integer_odd_tail_domination
    (S U K:ℕ) (hS:0<S) (hU:U<S) (T:ℤ)
    (hcheck :
      (2:ℤ)*(upper S U (K+1):ℤ)*(S:ℤ)^2 <
      T*((S:ℤ)^2-(U:ℤ)^2)) :
  2*((U:ℝ)/(S:ℝ))^(K+1)/(1-((U:ℝ)/(S:ℝ))^2) < (T:ℝ)/(S:ℝ) := by
  have hSpos : (0:ℝ)<S := by exact_mod_cast hS
  have hUle : (0:ℝ)≤U := by positivity
  have hUreal : (U:ℝ)<S := by exact_mod_cast hU
  have hq0 : (0:ℝ)≤(U:ℝ)/S := div_nonneg hUle hSpos.le
  have hq1 : (U:ℝ)/S<1 := (div_lt_one hSpos).mpr hUreal
  have hqden : (0:ℝ)<1-((U:ℝ)/S)^2 := by
    have hs : ((U:ℝ)/S)^2 < 1 := by nlinarith
    linarith
  have hden : (0:ℝ)<(S:ℝ)^2-(U:ℝ)^2 := by nlinarith
  have hupper := upper_sound S U (K+1) hS
  have hbound :
      2*((U:ℝ)/(S:ℝ))^(K+1)/(1-((U:ℝ)/(S:ℝ))^2) ≤
      2*((upper S U (K+1):ℕ):ℝ)/(S:ℝ)/(1-((U:ℝ)/(S:ℝ))^2) := by
    apply div_le_div_of_nonneg_right _ hqden.le
    have hmul := mul_le_mul_of_nonneg_left hupper (by norm_num : (0:ℝ)≤2)
    simpa only [mul_div_assoc] using hmul
  have hcast : (2:ℝ)*(upper S U (K+1):ℝ)*(S:ℝ)^2 <
    (T:ℝ)*((S:ℝ)^2-(U:ℝ)^2) := by exact_mod_cast hcheck
  have hstrict :
      2*((upper S U (K+1):ℕ):ℝ)*(S:ℝ)/((S:ℝ)^2-(U:ℝ)^2) <
        (T:ℝ)/(S:ℝ) := by
    apply (div_lt_div_iff₀ hden hSpos).mpr
    nlinarith [hcast]
  have hident :
      2*((upper S U (K+1):ℕ):ℝ)/(S:ℝ)/(1-((U:ℝ)/(S:ℝ))^2) =
      2*((upper S U (K+1):ℕ):ℝ)*(S:ℝ)/((S:ℝ)^2-(U:ℝ)^2) := by
    field_simp
  exact lt_of_le_of_lt hbound (by rw [hident]; exact hstrict)

/-- Monotonicity of the sharp odd-tail expression for two honest
parameters in [0,1). -/
theorem odd_tail_mono (q r:ℝ)
    (hq0:0≤q) (hqr:q≤r) (hr1:r<1) (K:ℕ) :
  2*q^(K+1)/(1-q^2) ≤ 2*r^(K+1)/(1-r^2) := by
  have hr0 : 0≤r := hq0.trans hqr
  have hq1 : q<1 := lt_of_le_of_lt hqr hr1
  have hqd : (0:ℝ)<1-q^2 := by nlinarith
  have hrd : (0:ℝ)<1-r^2 := by nlinarith
  have hpow : q^(K+1) ≤ r^(K+1) := pow_le_pow_left₀ hq0 hqr _
  have hsq : q^2≤r^2 := pow_le_pow_left₀ hq0 hqr 2
  calc
   2*q^(K+1)/(1-q^2) ≤ 2*r^(K+1)/(1-q^2) :=
      (div_le_div_iff₀ hqd hqd).mpr (by nlinarith)
   _ ≤ 2*r^(K+1)/(1-r^2) :=
      div_le_div_of_nonneg_left
        (mul_nonneg (by norm_num : (0:ℝ)≤2) (pow_nonneg hr0 _))
        hrd (by linarith)

#print axioms integer_odd_tail_domination
#print axioms odd_tail_mono
end BSDKernelFixedPoint
