
/-- /solve step 11 (/impossible): THE HEAD-AND-TAIL CERTIFICATE FOR W1'. The tail integral of a q-series kernel
with |a_k| ≤ k is within Σ_{k ≥ K} e^{-ck}/c² of its first K terms; so T ≠ 0 is certified by a finite head
sum beating an explicit geometric tail. -/
theorem tail_integral_head_bound {a : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (ha : ∀ k, |a k| ≤ k) (K : ℕ) :
    |(∫ x in Ioi (1 : ℝ), Real.log x * ∑' k : ℕ, a k * exp (-(c * k * x))) -
      ∑ k ∈ Finset.range K, a k * ∫ x in Ioi (1 : ℝ), exp (-((c * k) * x)) * Real.log x| ≤
      ∑' k : ℕ, exp (-c * (k + K : ℕ)) / c ^ 2 := by
  rw [tail_integral_tsum' hc ha]
  set b : ℕ → ℝ := fun k => a k * ∫ x in Ioi (1 : ℝ), exp (-((c * k) * x)) * Real.log x with hb
  have hbk : ∀ k, |b k| ≤ exp (-c * k) / c ^ 2 := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have : a 0 = 0 := by simpa using ha 0
      simp [b, this]; positivity
    · have hck : 0 < c * k := by positivity
      have hI0 : 0 ≤ ∫ x in Ioi (1 : ℝ), exp (-((c * k) * x)) * Real.log x :=
        setIntegral_nonneg measurableSet_Ioi (fun x hx => mul_nonneg (exp_pos _).le (Real.log_nonneg (le_of_lt hx)))
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      simp only [b]
      rw [abs_mul, abs_of_nonneg hI0]
      calc |a k| * ∫ x in Ioi (1 : ℝ), exp (-((c * k) * x)) * Real.log x
          ≤ k * (exp (-(c * k)) / (c * k) ^ 2) := mul_le_mul (ha k) (exp_log_tail_le hck) hI0 (by positivity)
        _ ≤ exp (-c * k) / c ^ 2 := by
            rw [show -(c * k) = -c * k by ring]
            have hkpos : (0 : ℝ) < k := by linarith
            have heq : (k : ℝ) * (exp (-c * k) / (c * k) ^ 2) = exp (-c * k) / c ^ 2 / k := by field_simp
            rw [heq]; exact div_le_self (by positivity) hk1
  have hg : Summable (fun k : ℕ => exp (-c * k) / c ^ 2) := by
    have := (summable_geometric_of_lt_one (exp_pos (-c)).le (exp_lt_one_iff.mpr (by linarith))).div_const (c ^ 2)
    refine this.congr (fun k => ?_)
    rw [← Real.exp_nat_mul]; ring_nf
  have hbs : Summable b := Summable.of_norm_bounded hg (fun k => by simpa [Real.norm_eq_abs] using hbk k)
  rw [← hbs.sum_add_tsum_nat_add K, add_sub_cancel_left]
  have hgs : Summable (fun k : ℕ => exp (-c * (k + K : ℕ)) / c ^ 2) := by
    have := (summable_nat_add_iff K).mpr hg
    exact this.congr (fun k => by push_cast; ring_nf)
  calc |∑' k, b (k + K)| ≤ ∑' k, |b (k + K)| :=
        by simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := fun k => b (k + K)) (by simpa [Real.norm_eq_abs] using (summable_nat_add_iff K).mpr hbs.abs)
    _ ≤ ∑' k : ℕ, exp (-c * (k + K : ℕ)) / c ^ 2 :=
        Summable.tsum_le_tsum (fun k => hbk (k + K)) ((summable_nat_add_iff K).mpr hbs.abs) hgs
