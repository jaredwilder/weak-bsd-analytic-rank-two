import UniversalCentralPositiveTail
import Mathlib
/-!
FINISHED general proof of actual positive L-series from a *single
finite rational certificate*: if finite weighted CM coefficient sum
beats the rigorous exact analytic tail, then the TRUE INFINITE
central modular L-value is strictly positive.

This is the missing mathematical connection to the independent
E80755 rational interval arithmetic certificate. The finite
2,400,000-coefficient certificate must still be verified IN LEAN.
-/
namespace GPT6Aux80755Pos
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
open Real

theorem hseries_summable
    (a:ℕ→ℝ) (ha:∀n, |a n|≤((n:ℝ)+1)^2)
    (q:ℝ) (hq0:0≤q) (hq1:q<1)
    (C:ℝ) (hC:0<C) :
  Summable (fun k:ℕ => a k*q^(k+1)/(C*((k+1:ℕ):ℝ))) := by
  have hs := (weighted_tail_summable q hq0 hq1 0).mul_right (C⁻¹)
  have hs' : Summable (fun k:ℕ => ((k+1:ℕ):ℝ)*q^(k+1)/C) := by
    simpa only [zero_add,div_eq_mul_inv] using hs
  apply Summable.of_norm_bounded hs'
  intro k
  rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg (pow_nonneg hq0 _),
       abs_of_pos (mul_pos hC (by positivity : 0<((k+1:ℕ):ℝ)))]
  have hb := ha k
  have hp : (0:ℝ)<((k+1:ℕ):ℝ) := by positivity
  apply (div_le_div_iff₀ (mul_pos hC hp) hC).mpr
  have hq : 0≤q^(k+1) := pow_nonneg hq0 _
  have hm := mul_le_mul_of_nonneg_right hb hq
  have heq : ((k:ℝ)+1)^2 = (((k+1:ℕ):ℝ))^2 := by push_cast; ring
  rw [heq] at hm
  nlinarith [mul_self_nonneg (((k+1:ℕ):ℝ))]

/-- Direct finite proof target: a finite CM arithmetic certificate
is SUFFICIENT to prove strictly positive true central L value. -/
theorem exact_analytic_central_value_pos_of_finite_cert
    (a:ℕ→ℝ) (ha:∀n, |a n|≤((n:ℝ)+1)^2)
    (q:ℝ) (hq0:0≤q) (hq1:q<1)
    (C:ℝ) (hC:0<C) (K:ℕ)
    (hfinite : q^(K+1)/C *
       (((K+1:ℕ):ℝ)/(1-q)+q/(1-q)^2) <
      ∑ k∈Finset.range K, a k*q^(k+1)/(C*((k+1:ℕ):ℝ))) :
    0 < ∑' k:ℕ, a k*q^(k+1)/(C*((k+1:ℕ):ℝ)) := by
  let f:ℕ→ℝ := fun k => a k*q^(k+1)/(C*((k+1:ℕ):ℝ))
  have hs : Summable f := hseries_summable a ha q hq0 hq1 C hC
  have heq : (∑'k:ℕ, f k) =
       (∑ k∈Finset.range K, f k) + (∑'j:ℕ, f (j+K)) :=
      (hs.sum_add_tsum_nat_add K).symm
  have htail : |∑'j:ℕ, f (j+K)| ≤
      q^(K+1)/C * (((K+1:ℕ):ℝ)/(1-q)+q/(1-q)^2) := by
    exact coefficient_central_series_tail_le_geometric
      a ha q hq0 hq1 C hC K
  have hbound := neg_abs_le (∑'j:ℕ, f (j+K))
  change 0<∑'k:ℕ,f k
  rw [heq]
  change q^(K+1)/C * _ < ∑ k∈Finset.range K, f k at hfinite
  linarith

#print axioms exact_analytic_central_value_pos_of_finite_cert
end GPT6Aux80755Pos
