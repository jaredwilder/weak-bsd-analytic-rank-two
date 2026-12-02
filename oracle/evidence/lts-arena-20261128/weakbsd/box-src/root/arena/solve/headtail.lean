import Mathlib

/-- GAP-1 certificate, general: a summable real series is positive once a finite head exceeds the absolute
    tail bound. With the rapidly converging series for L(E,1), one finite computation then certifies
    L(E,1) ≠ 0 for any curve. -/
theorem tsum_pos_of_head_tail (f : ℕ → ℝ) (hf : Summable f) (N : ℕ) (T : ℝ)
    (htail : ∀ M, ∑ i ∈ Finset.range M, |f (i + N)| ≤ T)
    (hhead : T < ∑ i ∈ Finset.range N, f i) :
    0 < ∑' i, f i := by
  rw [← hf.sum_add_tsum_nat_add N]
  have hs : Summable (fun i => f (i + N)) := (summable_nat_add_iff N).2 hf
  have habs : Summable (fun i => |f (i + N)|) := hs.abs
  have h1 : |∑' i, f (i + N)| ≤ ∑' i, |f (i + N)| := by
    simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := fun i => f (i + N)) (by simpa [Real.norm_eq_abs] using habs)
  have h2 : ∑' i, |f (i + N)| ≤ T := habs.tsum_le_of_sum_range_le htail
  have h3 := neg_abs_le (∑' i, f (i + N))
  linarith

#print axioms tsum_pos_of_head_tail
