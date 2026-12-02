
/- /solve#3 step 20 /thinkbigger: ContinuousOn closed in the same step as decay, and the family real kernel
packed with EVERY analytic conjunct of En_kernel_head_gap except Gr/Mellin + head certificate:
ContinuousOn, hFE, hdec, hser - every prime n ≡ 5 mod 8, one theorem. -/
theorem sum_sq_geom (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ 2 * r ^ k) := by
  have hrn : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1
  have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 hrn
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hrn
  have h0 := summable_geometric_of_lt_one hr0 hr1
  refine ((h2.add (h1.mul_left 2)).add h0).congr (fun k => ?_)
  simp only [pow_one]
  ring

theorem series_contOn (b : ℕ → ℝ) (hb : ∀ k : ℕ, |b k| ≤ ((k : ℝ) + 1) ^ 2) (a : ℝ) (ha : 0 < a) :
    ContinuousOn (fun x : ℝ => ∑' k : ℕ, b k * Real.exp (-(a * (k + 1) * x))) (Set.Ioi 0) := by
  intro x hx
  have hx0 : (0 : ℝ) < x := hx
  set r := Real.exp (-(a * (x / 2))) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    have h := Real.exp_lt_exp.mpr (show -(a * (x / 2)) < 0 by nlinarith)
    rw [Real.exp_zero] at h
    exact h
  have hc : ContinuousOn (fun y : ℝ => ∑' k : ℕ, b k * Real.exp (-(a * (k + 1) * y))) (Set.Ioi (x / 2)) := by
    refine continuousOn_tsum (fun k => (by fun_prop : Continuous fun y : ℝ =>
      b k * Real.exp (-(a * (k + 1) * y))).continuousOn) (sum_sq_geom r hr0 hr1) (fun k y hy => ?_)
    have hy' : x / 2 < y := hy
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hrk : r ^ k = Real.exp ((k : ℝ) * (-(a * (x / 2)))) := by rw [hr, ← Real.exp_nat_mul]
    have he : Real.exp (-(a * (k + 1) * y)) ≤ r ^ k := by
      rw [hrk]
      apply Real.exp_le_exp.mpr
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith [mul_nonneg (mul_nonneg ha.le hk) (sub_nonneg.mpr hy'.le), mul_pos ha (show (0 : ℝ) < y by linarith)]
    exact mul_le_mul (hb k) he (Real.exp_pos _).le (by positivity)
  exact (hc.continuousAt (Ioi_mem_nhds (by linarith))).continuousWithinAt

open Filter Asymptotics in
/-- **THE FAMILY REAL KERNEL, all analytic conjuncts but Gr/Mellin**: every prime n ≡ 5 mod 8. -/
theorem En_real_kernel_full (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (W E : WeierstrassCurve ℚ)
    (hW : ∀ m : ℕ, m ≠ 0 → W.LFunction m = jacobiSym (m : ℤ) n * E.LFunction m)
    (hE : ∀ m : ℕ, E.LFunction m = hcE m) (hL : ∀ m : ℕ, |W.LFunction m| ≤ (m : ℤ) ^ 2) :
    ∃ (Fr : ℝ → ℝ) (M κ c d : ℝ), 0 < M ∧ κ ≠ 0 ∧ 0 < c ∧ 0 < d ∧ ContinuousOn Fr (Set.Ioi 0) ∧
      (∀ x : ℝ, 0 < x → Fr (1 / x) = -(M * x ^ 2) * Fr (M * x)) ∧
      ((fun x => Fr x) =O[atTop] (fun x => Real.exp (-d * x))) ∧
      (∀ x : ℝ, 0 < x → Fr x = κ * ∑' k : ℕ, ((W.LFunction (k + 1) : ℤ) : ℝ) *
        Real.exp (-(c / Real.sqrt M * (k + 1) * x))) := by
  obtain ⟨Fr, M, κ, c, d, hM, hκ, hc, hd, hFE, hdec, hser⟩ := En_real_kernel_dec n hn W E hW hE hL
  refine ⟨Fr, M, κ, c, d, hM, hκ, hc, hd, ?_, hFE, hdec, hser⟩
  have hb : ∀ k : ℕ, |((W.LFunction (k + 1) : ℤ) : ℝ)| ≤ ((k : ℝ) + 1) ^ 2 := by
    intro k
    have h := hL (k + 1)
    have h' : |((W.LFunction (k + 1) : ℤ) : ℝ)| ≤ (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2 := by exact_mod_cast h
    simpa using h'
  have ha : 0 < c / Real.sqrt M := div_pos hc (Real.sqrt_pos.mpr hM)
  exact (continuousOn_const.mul (series_contOn _ hb _ ha)).congr (fun x hx => hser x hx)

#print axioms series_contOn
#print axioms En_real_kernel_full
