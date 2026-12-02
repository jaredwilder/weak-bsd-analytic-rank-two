
/- /solve#3 step 19 kbk r1: the DECAY conjunct (hdec) of En_kernel_head_gap for the family kernel, every n.
Any series with |b_k| ≤ (k+1)² decays like e^{-ax}: for x ≥ 1 each term is ≤ (k+1)² e^{-ak} e^{-ax}. -/
open Filter Asymptotics in
theorem series_decay (b : ℕ → ℝ) (hb : ∀ k : ℕ, |b k| ≤ ((k : ℝ) + 1) ^ 2) (a : ℝ) (ha : 0 < a) :
    (fun x : ℝ => ∑' k : ℕ, b k * Real.exp (-(a * (k + 1) * x))) =O[atTop] (fun x => Real.exp (-a * x)) := by
  set r := Real.exp (-a) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    have h := Real.exp_lt_exp.mpr (show -a < 0 by linarith)
    rw [Real.exp_zero] at h
    exact h
  have hrn : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1
  have S : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ 2 * r ^ k) := by
    have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 hrn
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hrn
    have h0 := summable_geometric_of_lt_one hr0 hr1
    refine ((h2.add (h1.mul_left 2)).add h0).congr (fun k => ?_)
    simp only [pow_one]
    ring
  set C := ∑' k : ℕ, ((k : ℝ) + 1) ^ 2 * r ^ k
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hg : HasSum (fun k : ℕ => ((k : ℝ) + 1) ^ 2 * r ^ k * Real.exp (-a * x)) (C * Real.exp (-a * x)) :=
    S.hasSum.mul_right _
  rw [Real.norm_eq_abs (Real.exp (-a * x)), abs_of_pos (Real.exp_pos _)]
  refine tsum_of_norm_bounded hg (fun k => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hrk : r ^ k = Real.exp ((k : ℝ) * (-a)) := by rw [hr, ← Real.exp_nat_mul]
  have he : Real.exp (-(a * (k + 1) * x)) ≤ r ^ k * Real.exp (-a * x) := by
    rw [hrk, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith [mul_nonneg (mul_nonneg ha.le hk) (sub_nonneg.mpr hx)]
  calc |b k| * Real.exp (-(a * (k + 1) * x))
      ≤ ((k : ℝ) + 1) ^ 2 * (r ^ k * Real.exp (-a * x)) :=
        mul_le_mul (hb k) he (Real.exp_pos _).le (by positivity)
    _ = ((k : ℝ) + 1) ^ 2 * r ^ k * Real.exp (-a * x) := by ring

open Filter Asymptotics in
/-- **hdec for the family kernel**, every prime n ≡ 5 mod 8 (given the CLEAN peer bound |a_W(m)| ≤ m²). -/
theorem En_real_kernel_dec (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (W E : WeierstrassCurve ℚ)
    (hW : ∀ m : ℕ, m ≠ 0 → W.LFunction m = jacobiSym (m : ℤ) n * E.LFunction m)
    (hE : ∀ m : ℕ, E.LFunction m = hcE m) (hL : ∀ m : ℕ, |W.LFunction m| ≤ (m : ℤ) ^ 2) :
    ∃ (Fr : ℝ → ℝ) (M κ c d : ℝ), 0 < M ∧ κ ≠ 0 ∧ 0 < c ∧ 0 < d ∧
      (∀ x : ℝ, 0 < x → Fr (1 / x) = -(M * x ^ 2) * Fr (M * x)) ∧
      ((fun x => Fr x) =O[atTop] (fun x => Real.exp (-d * x))) ∧
      (∀ x : ℝ, 0 < x → Fr x = κ * ∑' k : ℕ, ((W.LFunction (k + 1) : ℤ) : ℝ) *
        Real.exp (-(c / Real.sqrt M * (k + 1) * x))) := by
  obtain ⟨Fr, M, κ, c, hM, hκ, hc, hFE, hser, -⟩ := En_real_kernel n hn W E hW hE
  have ha : 0 < c / Real.sqrt M := div_pos hc (Real.sqrt_pos.mpr hM)
  refine ⟨Fr, M, κ, c, c / Real.sqrt M, hM, hκ, hc, ha, hFE, ?_, hser⟩
  have hb : ∀ k : ℕ, |((W.LFunction (k + 1) : ℤ) : ℝ)| ≤ ((k : ℝ) + 1) ^ 2 := by
    intro k
    have h := hL (k + 1)
    have h' : |((W.LFunction (k + 1) : ℤ) : ℝ)| ≤ (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2 := by exact_mod_cast h
    simpa using h'
  have hdec := (series_decay _ hb _ ha).const_mul_left κ
  refine hdec.congr' ?_ (Eventually.of_forall fun _ => rfl)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact (hser x hx).symm

#print axioms series_decay
#print axioms En_real_kernel_dec
