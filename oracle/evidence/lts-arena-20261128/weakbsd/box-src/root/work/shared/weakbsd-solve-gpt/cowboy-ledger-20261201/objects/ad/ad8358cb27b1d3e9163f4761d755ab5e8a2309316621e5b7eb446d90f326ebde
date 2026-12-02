import Mathlib

open Real

/-- hdom from ONE rational certificate, any coefficients a and rate c > 0: with r = exp(-c t0) ≤ rU, a head at
    rate rU bounded by H, partial tails at r bounded by T and H + T < g0, the exponential tail
    Σ' |a n| exp(-c (n+1) t) is below g0 for EVERY t ≥ t0 - the exact hdom shape of block_value_pos_of_dominant. -/
theorem hdom_of_rational_cert (a : ℕ → ℝ) (c t0 rU g0 : ℝ) (hc : 0 < c) (hr : exp (-(c * t0)) ≤ rU)
    (hs : Summable (fun n : ℕ => |a n| * exp (-(c * t0)) ^ (n + 1))) (M : ℕ) (H T : ℝ)
    (hH : ∑ n ∈ Finset.range M, |a n| * rU ^ (n + 1) ≤ H)
    (hT : ∀ K, ∑ n ∈ Finset.range K, |a (n + M)| * exp (-(c * t0)) ^ (n + M + 1) ≤ T)
    (hlt : H + T < g0) :
    ∀ t, t0 ≤ t → ∑' n : ℕ, |a n| * exp (-(c * (n + 1) * t)) < g0 := by
  intro t ht
  set r := exp (-(c * t0)) with hrdef
  have h0 : 0 ≤ r := (exp_pos _).le
  have hpow : ∀ n : ℕ, exp (-(c * (n + 1) * t)) ≤ r ^ (n + 1) := by
    intro n
    rw [hrdef, ← Real.exp_nat_mul]
    apply exp_le_exp.mpr
    push_cast
    have : 0 ≤ c * ((n : ℝ) + 1) := by positivity
    nlinarith
  have hle : ∀ n : ℕ, |a n| * exp (-(c * (n + 1) * t)) ≤ |a n| * r ^ (n + 1) :=
    fun n => mul_le_mul_of_nonneg_left (hpow n) (abs_nonneg _)
  have hs2 : Summable (fun n : ℕ => |a n| * exp (-(c * (n + 1) * t))) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (abs_nonneg _) (exp_pos _).le) hle hs
  have hhead : ∑ n ∈ Finset.range M, |a n| * r ^ (n + 1) ≤ H := by
    refine le_trans (Finset.sum_le_sum fun n _ => ?_) hH
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hr _) (abs_nonneg _)
  have hfull : ∑' n : ℕ, |a n| * r ^ (n + 1) < g0 := by
    rw [← hs.sum_add_tsum_nat_add M]
    have hs' : Summable (fun n => |a (n + M)| * r ^ (n + M + 1)) := (summable_nat_add_iff M).2 hs
    have htail : ∑' n, |a (n + M)| * r ^ (n + M + 1) ≤ T := hs'.tsum_le_of_sum_range_le hT
    linarith
  exact lt_of_le_of_lt (hs2.tsum_le_tsum hle hs) hfull

#print axioms hdom_of_rational_cert
