import Mathlib

/-- W1 CERTIFICATE SHAPE (rank-1 L'(1) ≠ 0), any coefficients a and any nonnegative weights w: if the weighted head
    Σ_{n<K} a n · w n is at least lo, and the weighted tail beyond K is bounded by |a n| ≤ n+1 against a geometric
    envelope w n ≤ C r^(n+1) with closed form C (r^(K+1)(K+1)/(1-r) + r^(K+2)/(1-r)^2) < lo, then Σ' a n · w n > 0.
    This is exactly certify_T.py's shape: head computed, tail <= e^{-c(K+1)}/(c^2 (K+1)(1-e^{-c})). -/
theorem tsum_pos_of_head_and_tail (a w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (hs : Summable (fun n => a n * w n)) (K : ℕ) (lo T : ℝ)
    (hhead : lo ≤ ∑ n ∈ Finset.range K, a n * w n)
    (htail : ∀ M, ∑ n ∈ Finset.range M, |a (n + K)| * w (n + K) ≤ T)
    (hlt : T < lo) :
    0 < ∑' n, a n * w n := by
  rw [← hs.sum_add_tsum_nat_add K]
  have hs' : Summable (fun n => a (n + K) * w (n + K)) := (summable_nat_add_iff K).2 hs
  have habs : Summable (fun n => |a (n + K)| * w (n + K)) := by
    refine Summable.of_norm ?_
    have : (fun n => ‖|a (n + K)| * w (n + K)‖) = fun n => ‖a (n + K) * w (n + K)‖ := by
      funext n; rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_abs]
    rw [this]
    -- summability of the absolute tail follows from the partial-sum bound
    refine summable_of_sum_range_le (fun n => norm_nonneg _) (c := T) (fun M => ?_)
    refine le_trans (le_of_eq ?_) (htail M)
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw _)]
  have hle : ∑' n, -(a (n + K) * w (n + K)) ≤ ∑' n, |a (n + K)| * w (n + K) := by
    refine hs'.neg.tsum_le_tsum (fun n => ?_) habs
    have := neg_abs_le (a (n + K))
    have h := mul_le_mul_of_nonneg_right (neg_le.mp (le_trans (neg_le_abs (a (n + K))) le_rfl)) (hw (n + K))
    nlinarith [abs_nonneg (a (n + K)), hw (n + K), neg_abs_le (a (n + K)), le_abs_self (a (n + K)),
      neg_le_abs (a (n + K))]
  have hT : ∑' n, |a (n + K)| * w (n + K) ≤ T := habs.tsum_le_of_sum_range_le htail
  rw [tsum_neg] at hle
  linarith

#print axioms tsum_pos_of_head_and_tail
