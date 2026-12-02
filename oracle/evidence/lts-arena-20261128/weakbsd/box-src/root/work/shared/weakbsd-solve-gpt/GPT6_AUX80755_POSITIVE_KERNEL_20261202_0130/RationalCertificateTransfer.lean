import Auxiliary80755CertifiedQ
import FiniteDominanceCloseGate
import Mathlib
/-!
MAIN certificate-to-theorem bridge. Converts the FULL true central
E80755 infinite real L-series positivity problem into one FINITE
strict inequality in exact rational QL/QU and original integer
Hasse-Weil Fourier coefficients. Unlike previous transfer, even
irrational e^{-C} disappears from the finite arithmetic certificate.
-/
namespace GPT6Aux80755Pos
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
open Real

noncomputable def lowerFiniteTerm (a:ℕ→ℝ) (k:ℕ) : ℝ :=
  if 0≤a k then a k*QL^(k+1)/((k+1:ℕ):ℝ)
  else a k*QU^(k+1)/((k+1:ℕ):ℝ)

noncomputable def rationalUpperTail (K:ℕ) : ℝ :=
  QU^(K+1)*(((K+1:ℕ):ℝ)/(1-QU)+QU/(1-QU)^2)

private theorem hQLpos : 0≤QL := by norm_num [QL]
private theorem hQUpos : 0≤QU := by norm_num [QU]
private theorem hQUlt : QU<1 := by norm_num [QU]

/-- The rigorous exact rational tail expression is MONOTONE on [0,1).
This avoids any unproved or brittle differentiation of rational
functions. Pointwise nonnegative geometric series comparison. -/
theorem weighted_tail_le_of_q_le
    (q r:ℝ) (hq0:0≤q) (hqr:q≤r) (hr1:r<1) (K:ℕ) :
  q^(K+1)*(((K+1:ℕ):ℝ)/(1-q)+q/(1-q)^2) ≤
  r^(K+1)*(((K+1:ℕ):ℝ)/(1-r)+r/(1-r)^2) := by
  have hr0 : 0≤r := hq0.trans hqr
  rw [←weighted_geometric_tail_exact q hq0 (lt_of_le_of_lt hqr hr1) K,
      ←weighted_geometric_tail_exact r hr0 hr1 K]
  apply (weighted_tail_summable q hq0 (lt_of_le_of_lt hqr hr1) K).tsum_le_tsum
      _ (weighted_tail_summable r hr0 hr1 K)
  intro j
  apply mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hq0 hqr _)
    (by positivity : 0≤((j+K+1:ℕ):ℝ))

/-- For EACH actual elliptic Fourier coefficient (sign can be positive,
negative or zero), the exact rational QL/QU term is a TRUE lower
bound on the corresponding transcendental central q coefficient. -/
theorem lowerFiniteTerm_le_true (a:ℕ→ℝ) (k:ℕ) :
    lowerFiniteTerm a k ≤
      a k*q80755^(k+1)/((k+1:ℕ):ℝ) := by
  obtain ⟨hl,hu⟩ := true_aux80755_q_30_digit_rational_interval
  have hL : 0≤QL := hQLpos
  have hQ : 0≤q80755 := (q80755_pos).le
  have hUL : q80755≤QU := hu.le
  have hnum : (0:ℝ)<((k+1:ℕ):ℝ) := by positivity
  unfold lowerFiniteTerm
  by_cases ha:0≤a k
  · rw [if_pos ha]
    apply (div_le_div_iff₀ hnum hnum).mpr
    have hb := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hL hl.le (k+1)) ha
    nlinarith
  · rw [if_neg ha]
    apply (div_le_div_iff₀ hnum hnum).mpr
    have hb := mul_le_mul_of_nonpos_left
      (pow_le_pow_left₀ hQ hUL (k+1)) (le_of_not_ge ha)
    nlinarith

/-- EXACT purely rational finite certificate: NO π, sqrt, exp or
infinite sum appears on the left or right. Every constant is a
kernel-certified rational bound for the actual E80755 values.
The remaining task is to verify this for K=2400000 with the TRUE
CM coefficients, using integer fixedpoint interval arithmetic. -/
noncomputable def rationalFiniteCertificate (a:ℕ→ℝ) (K:ℕ) : Prop :=
  rationalUpperTail K <
      ∑ k∈Finset.range K, lowerFiniteTerm a k

/-- The entire genuine E80755 analytic infinite-series positivity
is a consequence of ONE all-RATIONAL finite certificate. ALL
irrational analytic tail and parameter uncertainty eliminated.
This lemma is fully kernel proved and DOES NOT assert the finite
inequality is true without its certificate. -/
theorem actual_E80755_pos_of_rational_finite_certificate
    (a:ℕ→ℝ) (ha:∀n, |a n|≤((n:ℝ)+1)^2) (K:ℕ)
    (hcert:rationalFiniteCertificate a K) :
    0 < ∑' k:ℕ, a k*q80755^(k+1) /
      (GPT62AuxTwist.C*((k+1:ℕ):ℝ)) := by
  apply exact_analytic_central_value_pos_of_finite_cert
      a ha q80755 (q80755_pos).le q80755_lt_one
      GPT62AuxTwist.C GPT62AuxTwist.Cpos K
  unfold rationalFiniteCertificate at hcert
  have htail : q80755^(K+1)*
    (((K+1:ℕ):ℝ)/(1-q80755)+q80755/(1-q80755)^2) ≤
        rationalUpperTail K := by
    exact weighted_tail_le_of_q_le q80755 QU (q80755_pos).le
      (true_aux80755_q_30_digit_rational_interval).2.le hQUlt K
  have hsum : ∑ k∈Finset.range K, lowerFiniteTerm a k ≤
       ∑ k∈Finset.range K, a k*q80755^(k+1) /
           ((k+1:ℕ):ℝ) := by
    apply Finset.sum_le_sum
    intro k hk
    exact lowerFiniteTerm_le_true a k
  have hmain : q80755^(K+1)*
     (((K+1:ℕ):ℝ)/(1-q80755)+q80755/(1-q80755)^2) <
      ∑ k∈Finset.range K, a k*q80755^(k+1) / ((k+1:ℕ):ℝ) :=
        lt_of_le_of_lt htail (lt_of_lt_of_le hcert hsum)
  have hCpos := GPT62AuxTwist.Cpos
  change q80755^(K+1)/GPT62AuxTwist.C *
     (((K+1:ℕ):ℝ)/(1-q80755)+q80755/(1-q80755)^2) <
        ∑ k∈Finset.range K, a k*q80755^(k+1) /
          (GPT62AuxTwist.C*((k+1:ℕ):ℝ))
  have hsumC :
      (∑ k∈Finset.range K, a k*q80755^(k+1) /
        (GPT62AuxTwist.C*((k+1:ℕ):ℝ))) =
      (∑ k∈Finset.range K, a k*q80755^(k+1)/((k+1:ℕ):ℝ)) /
        GPT62AuxTwist.C := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [hsumC]
  have hh := div_lt_div_of_pos_right hmain hCpos
  simpa only [div_mul_eq_mul_div] using hh

#print axioms weighted_tail_le_of_q_le
#print axioms lowerFiniteTerm_le_true
#print axioms actual_E80755_pos_of_rational_finite_certificate
end GPT6Aux80755Pos
