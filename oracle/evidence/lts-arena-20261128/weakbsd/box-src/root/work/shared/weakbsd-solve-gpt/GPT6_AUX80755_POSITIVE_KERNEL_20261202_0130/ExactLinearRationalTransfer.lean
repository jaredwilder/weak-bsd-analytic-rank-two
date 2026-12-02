import ExactLinearCentralTail
import RationalCertificateTransfer
import Mathlib
/-!
Latest cross-agent upgraded Hasse bound 2n replaces the old n²
bound, reducing valid auxiliary E80755 finite coefficient witness from
2.4m to ~875000. End-to-end conversion from ONE purely RATIONAL
finite inequality (with genuine coefficients) to the TRUE infinite
positive central analytic series, including proven q30 enclosure.
-/
namespace GPT6Aux80755Pos
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
open Real

noncomputable def rationalLinearTail (K:ℕ) : ℝ :=
  2*QU^(K+1)/(1-QU)

noncomputable def rationalLinearCertificate (a:ℕ→ℝ) (K:ℕ) : Prop :=
  rationalLinearTail K < ∑ k∈Finset.range K, lowerFiniteTerm a k

/-- The sharper linear geometric tail grows monotonically with q.
No numerical differentiation or unproved approximation. -/
theorem exact_linear_tail_mono (q r:ℝ)
    (hq0:0≤q) (hqr:q≤r) (hr1:r<1) (K:ℕ) :
  2*q^(K+1)/(1-q) ≤ 2*r^(K+1)/(1-r) := by
  have hr0 : 0≤r := hq0.trans hqr
  have hqden : 0<1-q := sub_pos.mpr (lt_of_le_of_lt hqr hr1)
  have hrden : 0<1-r := sub_pos.mpr hr1
  have hpow : q^(K+1)≤r^(K+1) := pow_le_pow_left₀ hq0 hqr _
  have htop : 2*q^(K+1)≤2*r^(K+1) := by nlinarith
  calc
   2*q^(K+1)/(1-q) ≤ 2*r^(K+1)/(1-q) :=
      (div_le_div_iff₀ hqden hqden).mpr (by
        nlinarith [mul_pos hqden hqden])
   _ ≤ 2*r^(K+1)/(1-r) := by
       exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num : (0:ℝ)≤2)
          (pow_nonneg hr0 _)) hrden (by linarith)

/-- Given the exact real |a(n)|≤2n bound, strict positivity of a
RATIONAL expression with only QU and original integer coefficients
certifies positivity of the original untruncated central L-value.
This is the high-leverage 875k witness gate. -/
theorem true_central_series_positive_of_rational_linear_cert
    (a:ℕ→ℝ) (hquad:∀ k, |a k|≤((k:ℝ)+1)^2)
    (hlinear:∀ k, |a k|≤2*((k+1:ℕ):ℝ))
    (K:ℕ) (hcert:rationalLinearCertificate a K) :
    0 < ∑' k:ℕ, a k*q80755^(k+1)/
        (GPT62AuxTwist.C*((k+1:ℕ):ℝ)) := by
  let C := GPT62AuxTwist.C
  let q := q80755
  let f:ℕ→ℝ := fun k => a k*q^(k+1)/(C*((k+1:ℕ):ℝ))
  have hC : 0<C := GPT62AuxTwist.Cpos
  have hq0 : 0≤q := (q80755_pos).le
  have hq1 : q<1 := q80755_lt_one
  have hs : Summable f := hseries_summable a hquad q hq0 hq1 C hC
  have hsplit : (∑'k:ℕ, f k) =
      (∑ k∈Finset.range K,f k)+(∑'j:ℕ, f (j+K)) :=
      (hs.sum_add_tsum_nat_add K).symm
  have htail : |∑'j:ℕ,f (j+K)| ≤ 2*q^(K+1)/(C*(1-q)) :=
      exact_linear_weighted_central_tail_bound a hlinear q hq0 hq1 C hC K
  have htailr : 2*q^(K+1)/(1-q) ≤ rationalLinearTail K := by
    change 2*q80755^(K+1)/(1-q80755) ≤
      2*QU^(K+1)/(1-QU)
    exact exact_linear_tail_mono q QU hq0
      (true_aux80755_q_30_digit_rational_interval).2.le (by norm_num [QU]) K
  have hsum : ∑ k∈Finset.range K, lowerFiniteTerm a k ≤
       ∑ k∈Finset.range K, a k*q^(k+1) / ((k+1:ℕ):ℝ) := by
    apply Finset.sum_le_sum
    intro k hk
    exact lowerFiniteTerm_le_true a k
  have hfinite : rationalLinearTail K <
      ∑ k∈Finset.range K, a k*q^(k+1)/((k+1:ℕ):ℝ) :=
      lt_of_lt_of_le hcert hsum
  have hpos : 2*q^(K+1)/(1-q) <
      ∑ k∈Finset.range K, a k*q^(k+1)/((k+1:ℕ):ℝ) :=
    lt_of_le_of_lt htailr hfinite
  have hposC := div_lt_div_of_pos_right hpos hC
  have hsumC : (∑ k∈Finset.range K, f k) =
     (∑ k∈Finset.range K, a k*q^(k+1)/((k+1:ℕ):ℝ))/C := by
    dsimp [f]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  have hpos' : 2*q^(K+1)/(C*(1-q)) <
      ∑ k∈Finset.range K,f k := by
    rw [hsumC]
    have he : 2*q^(K+1)/(C*(1-q)) =
        (2*q^(K+1)/(1-q))/C := by
       have hcne : C≠0 := hC.ne'
       have hqne : 1-q≠0 := sub_ne_zero.mpr (ne_of_gt hq1)
       field_simp [hcne,hqne]
    rw [he]
    exact hposC
  change 0<∑'k:ℕ,f k
  rw [hsplit]
  have hlow := neg_abs_le (∑'j:ℕ,f (j+K))
  linarith

#print axioms exact_linear_tail_mono
#print axioms true_central_series_positive_of_rational_linear_cert
end GPT6Aux80755Pos
