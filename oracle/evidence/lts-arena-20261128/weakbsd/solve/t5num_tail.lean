

theorem expneg_le_quad (x : ℝ) (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 / (1 + x + x ^ 2 / 2) := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) (Real.quadratic_le_exp_of_nonneg hx)

/-- envelope at a rational floor: for b ≥ b0 > 0, 4 e^{-b}/b² ≤ 4 / (b0² (1 + b0 + b0²/2)). -/
theorem env_num (b b0 : ℝ) (hb0 : 0 < b0) (h : b0 ≤ b) :
    4 * Real.exp (-b) / b ^ 2 ≤ 4 / (b0 ^ 2 * (1 + b0 + b0 ^ 2 / 2)) := by
  have hb : 0 < b := lt_of_lt_of_le hb0 h
  have he : Real.exp (-b) ≤ 1 / (1 + b0 + b0 ^ 2 / 2) := by
    refine le_trans (expneg_le_quad b hb.le) ?_
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hq : 0 < 1 + b0 + b0 ^ 2 / 2 := by positivity
  have he' : Real.exp (-b) * (1 + b0 + b0 ^ 2 / 2) ≤ 1 := by
    rw [le_div_iff₀ hq] at he; linarith
  have hsq : b0 ^ 2 ≤ b ^ 2 := by nlinarith
  nlinarith [Real.exp_pos (-b), sq_nonneg b0]

/-- THE T_5 NUMERIC CERTIFICATE + RANK-ONE CLOSE, any self-dual ε = -1 weight-2 pair whose kernel is
    Σ a_k e^{-c(k+1)t} with c ∈ [0.2221, 0.2222] (E_5: c = 2π/√800 = 0.22214...) and coefficient sign pattern of E_5
    below index 30 (a_0 = 1; only a_8 ≥ -3, a_12 ≥ -6, a_16 ≥ -2 may be negative): analytic order EXACTLY 1. -/
theorem rank_one_of_E5_pattern (P : WeakFEPair ℂ) (hfg : P.g = P.f) (h0 : P.f₀ = 0) (hg : P.g₀ = 0)
    (hk : P.k = 2) (he : P.ε = -1) (F : ℝ → ℝ) (hF : ∀ x, P.f x = (F x : ℂ))
    (hFE : ∀ x : ℝ, 0 < x → F (1 / x) = -(x ^ 2) * F x)
    (hint : IntegrableOn (fun t => Real.log t * F t) (Ioi 0))
    (a : ℕ → ℝ) (c : ℝ) (hc1 : 2221 / 10000 ≤ c) (hc2 : c ≤ 2222 / 10000) (ha : ∀ k, |a k| ≤ ((k : ℝ) + 1) ^ 2)
    (hser : ∀ t : ℝ, 1 < t → F t = ∑' k : ℕ, a k * Real.exp (-(c * (k + 1) * t)))
    (ha0 : a 0 = 1) (ha8 : -3 ≤ a 8) (ha12 : -6 ≤ a 12) (ha16 : -2 ≤ a 16) (ha28 : -10 ≤ a 28)
    (hsign : ∀ k, k < 30 → k ≠ 0 → k ≠ 8 → k ≠ 12 → k ≠ 16 → k ≠ 28 → 0 ≤ a k) :
    meromorphicOrderAt P.Λ 1 = 1 := by
  have hc : 0 < c := by linarith
  set w : ℕ → ℝ := fun k => ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(c * (k + 1) * t)) with hwdef
  have hw0 : ∀ k, 0 ≤ w k := fun k =>
    setIntegral_nonneg measurableSet_Ioi fun t ht => mul_nonneg (Real.log_nonneg (le_of_lt ht)) (Real.exp_pos _).le
  -- weight bounds
  have hwle : ∀ k : ℕ, w k ≤ 4 * Real.exp (-(c * (k + 1))) / (c * (k + 1)) ^ 2 := fun k =>
    logexp_weight_le (c * (k + 1)) (by positivity)
  have W0 : 17 / 10 ≤ w 0 := by
    have h := logexp_weight_ge (c * ((0 : ℕ) + 1)) 2 (by positivity) (by norm_num)
    simp only [Nat.cast_zero, zero_add, mul_one] at h
    have hl : (6931 / 10000 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have hE : 1 - 2 * c ≤ Real.exp (-(c * 2)) := by
      have := Real.add_one_le_exp (-(c * 2)); linarith
    have hpos : (0 : ℝ) < 1 - 2 * c := by linarith
    have key : 17 / 10 ≤ Real.log 2 * Real.exp (-(c * 2)) / c := by
      rw [le_div_iff₀ hc]
      nlinarith [mul_le_mul hl.le hE hpos.le (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]
    simpa [w] using le_trans key h
  have W8 : w 8 ≤ 21 / 100 := by
    refine le_trans (hwle 8) (le_trans (env_num _ (9 * (2221 / 10000)) (by norm_num) (by push_cast; nlinarith)) ?_)
    norm_num
  have W12 : w 12 ≤ 6 / 100 := by
    refine le_trans (hwle 12) (le_trans (env_num _ (13 * (2221 / 10000)) (by norm_num) (by push_cast; nlinarith)) ?_)
    norm_num
  have W16 : w 16 ≤ 24 / 1000 := by
    refine le_trans (hwle 16) (le_trans (env_num _ (17 * (2221 / 10000)) (by norm_num) (by push_cast; nlinarith)) ?_)
    norm_num
  have W28 : w 28 ≤ 35 / 10000 := by
    refine le_trans (hwle 28) (le_trans (env_num _ (29 * (2221 / 10000)) (by norm_num) (by push_cast; nlinarith)) ?_)
    norm_num
  -- head
  set L : ℕ → ℝ := fun k => if k = 0 then w 0 else if k = 8 then -3 * w 8 else if k = 12 then -6 * w 12
    else if k = 16 then -2 * w 16 else if k = 28 then -10 * w 28 else 0 with hL
  have hterm : ∀ k ∈ Finset.range 30, L k ≤ a k * w k := by
    intro k hk
    have hk30 : k < 30 := Finset.mem_range.mp hk
    simp only [hL]
    by_cases e0 : k = 0
    · subst e0; simp [ha0]
    by_cases e8 : k = 8
    · subst e8; simp; nlinarith [hw0 8]
    by_cases e12 : k = 12
    · subst e12; simp; nlinarith [hw0 12]
    by_cases e16 : k = 16
    · subst e16; simp; nlinarith [hw0 16]
    by_cases e28 : k = 28
    · subst e28; simp; nlinarith [hw0 28]
    simp only [e0, e8, e12, e16, e28, if_false]
    exact mul_nonneg (hsign k hk30 e0 e8 e12 e16 e28) (hw0 k)
  have hLsum : ∑ k ∈ Finset.range 30, L k = w 0 - 3 * w 8 - 6 * w 12 - 2 * w 16 - 10 * w 28 := by
    simp [hL, Finset.sum_range_succ]; ring
  have hhead : (31 / 50 : ℝ) ≤ ∑ k ∈ Finset.range 30,
      a k * ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(c * (k + 1) * t)) := by
    have := Finset.sum_le_sum hterm
    rw [hLsum] at this
    show (31 / 50 : ℝ) ≤ ∑ k ∈ Finset.range 30, a k * w k
    linarith
  -- tail
  set r := Real.exp (-c) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hrq : r ≤ 1 / (1 + 2221 / 10000 + (2221 / 10000) ^ 2 / 2) := by
    refine le_trans (expneg_le_quad c hc.le) ?_
    apply one_div_le_one_div_of_le (by positivity); nlinarith
  have hr1 : r < 1 := lt_of_le_of_lt hrq (by norm_num)
  have hC : 4 / c ^ 2 ≤ 4 / (2221 / 10000) ^ 2 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num); nlinarith
  have htail : ∀ M, ∑ n ∈ Finset.range M,
      |a (n + 30)| * ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(c * ((n + 30 : ℕ) + 1) * t)) ≤ 9 / 20 := by
    intro M
    have hgeo : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr0 hr1
    calc ∑ n ∈ Finset.range M, |a (n + 30)| * ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(c * ((n + 30 : ℕ) + 1) * t))
        ≤ ∑ n ∈ Finset.range M, (4 / c ^ 2) * r ^ 31 * r ^ n := by
          refine Finset.sum_le_sum fun n _ => ?_
          have := w1_env a c hc ha (n + 30)
          refine le_trans this (le_of_eq ?_)
          rw [hr, mul_assoc, ← pow_add]; ring_nf
      _ = (4 / c ^ 2) * r ^ 31 * ∑ n ∈ Finset.range M, r ^ n := by rw [Finset.mul_sum]
      _ ≤ (4 / c ^ 2) * r ^ 31 * (1 - r)⁻¹ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [← tsum_geometric_of_lt_one hr0 hr1]
          exact hgeo.sum_le_tsum _ (fun n _ => pow_nonneg hr0 n)
      _ ≤ (4 / (2221 / 10000) ^ 2) * (1 / (1 + 2221 / 10000 + (2221 / 10000) ^ 2 / 2)) ^ 31 *
            (1 - 1 / (1 + 2221 / 10000 + (2221 / 10000) ^ 2 / 2))⁻¹ := by
          have h1 : (1 - 1 / (1 + 2221 / 10000 + (2221 / 10000) ^ 2 / 2) : ℝ) ≤ 1 - r := by linarith
          have hpos : (0 : ℝ) < 1 - 1 / (1 + 2221 / 10000 + (2221 / 10000) ^ 2 / 2) := by norm_num
          gcongr
      _ ≤ 9 / 20 := by norm_num
  exact rank_one_of_T_cert P hfg h0 hg hk he F hF hFE hint a c hc ha hser 30 (31 / 50) (9 / 20) hhead htail
    (by norm_num)

#print axioms rank_one_of_E5_pattern
