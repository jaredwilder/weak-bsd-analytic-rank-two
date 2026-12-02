import Mathlib

/-- The certificate's TAIL input hT, any coefficients with |a j| ≤ j + 1 and any rate 0 ≤ r < 1: every partial tail
    beyond M is bounded by the closed form r/(1-r)^2 minus the first M+1 terms of Σ k r^k. -/
theorem tail_cert_of_linear_bound (a : ℕ → ℝ) (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1)
    (ha : ∀ j, |a j| ≤ j + 1) (M : ℕ) :
    ∀ K, ∑ n ∈ Finset.range K, |a (n + M)| * r ^ (n + M + 1) ≤
      r / (1 - r) ^ 2 - ∑ k ∈ Finset.range (M + 1), (k : ℝ) * r ^ k := by
  intro K
  set f : ℕ → ℝ := fun k => (k : ℝ) * r ^ k with hf
  have hnorm : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  have hs : Summable f := by
    simpa [hf] using (summable_pow_mul_geometric_of_norm_lt_one 1 hnorm)
  have htsum : ∑' k, f k = r / (1 - r) ^ 2 := by
    simpa [hf] using tsum_coe_mul_geometric_of_norm_lt_one hnorm
  have hfn : ∀ k, 0 ≤ f k := fun k => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h0 _)
  have hsplit := hs.sum_add_tsum_nat_add (M + 1)
  have hs' : Summable (fun n => f (n + (M + 1))) := (summable_nat_add_iff (M + 1)).2 hs
  have hpart : ∑ n ∈ Finset.range K, f (n + (M + 1)) ≤ ∑' n, f (n + (M + 1)) :=
    hs'.sum_le_tsum _ (fun n _ => hfn _)
  have hterm : ∀ n, |a (n + M)| * r ^ (n + M + 1) ≤ f (n + (M + 1)) := by
    intro n
    simp only [hf]
    have e : n + (M + 1) = n + M + 1 := by omega
    rw [e]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg h0 _)
    have := ha (n + M)
    push_cast at this ⊢
    linarith
  have hle : ∑ n ∈ Finset.range K, |a (n + M)| * r ^ (n + M + 1) ≤ ∑ n ∈ Finset.range K, f (n + (M + 1)) :=
    Finset.sum_le_sum fun n _ => hterm n
  linarith

#print axioms tail_cert_of_linear_bound
