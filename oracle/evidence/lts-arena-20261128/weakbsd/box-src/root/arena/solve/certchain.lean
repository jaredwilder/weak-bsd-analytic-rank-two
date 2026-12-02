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


/-- hhead from rational lower bounds, any index set: if every head term dominates a computable lower bound and
    the bounds already beat T, the head beats T. Turns the L(1) certificate into rational arithmetic. -/
theorem head_gt_of_lower {ι : Type*} (S : Finset ι) (f lo : ι → ℝ) (T : ℝ)
    (hlo : ∀ i ∈ S, lo i ≤ f i) (hT : T < ∑ i ∈ S, lo i) : T < ∑ i ∈ S, f i := by
  have h := Finset.sum_le_sum hlo
  linarith

section TL

open Real

/-- Certificate term bound with c known only to lie in a RATIONAL interval [cL, cU] (so 2π/√N never has to
    be computed exactly): positive terms use cU, negative terms use cL. Any coefficient sequence. -/
theorem head_term_lower_interval (a : ℕ → ℝ) (c cL cU : ℝ) (hL0 : 0 ≤ cL) (hcL : cL ≤ c) (hcU : c ≤ cU)
    (k n : ℕ) (hk : cU * n ≤ k) :
    (if 0 ≤ a n then a n * (1 - cU * n / k) ^ k else a n * (1 + cL * n)⁻¹) ≤ a n * exp (-(c * n)) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  split_ifs with hb
  · have h1 : (1 - cU * n / k) ^ k ≤ exp (-(cU * n)) := one_sub_div_pow_le_exp_neg hk
    have h2 : exp (-(cU * n)) ≤ exp (-(c * n)) := exp_le_exp.mpr (by nlinarith)
    exact mul_le_mul_of_nonneg_left (h1.trans h2) hb
  · have hpos : 0 < 1 + cL * n := by nlinarith
    have h1 : exp (-(c * n)) ≤ (1 + c * n)⁻¹ := by
      rw [exp_neg]; exact inv_anti₀ (by nlinarith) (by linarith [add_one_le_exp (c * n)])
    have h2 : (1 + c * n)⁻¹ ≤ (1 + cL * n)⁻¹ := inv_anti₀ hpos (by nlinarith)
    push_neg at hb
    exact mul_le_mul_of_nonpos_left (h1.trans h2) hb.le

end TL

/-- The assembled L(1) certificate, any coefficient sequence b: if the RATIONAL per-term lower bounds
    (c known only in [cL, cU]) over the first N terms beat the tail bound T, the series Σ b n e^{-cn} is positive. -/
theorem cert_series_pos (b : ℕ → ℝ) (c cL cU : ℝ) (hL0 : 0 ≤ cL) (hcL : cL ≤ c) (hcU : c ≤ cU)
    (hs : Summable (fun n => b n * Real.exp (-(c * n)))) (N k : ℕ) (hk : ∀ n < N, cU * n ≤ k) (T : ℝ)
    (htail : ∀ M, ∑ i ∈ Finset.range M, |b (i + N) * Real.exp (-(c * ((i + N : ℕ) : ℝ)))| ≤ T)
    (hcert : T < ∑ n ∈ Finset.range N,
        (if 0 ≤ b n then b n * (1 - cU * n / k) ^ k else b n * (1 + cL * n)⁻¹)) :
    0 < ∑' n, b n * Real.exp (-(c * n)) := by
  refine tsum_pos_of_head_tail _ hs N T (fun M => by simpa using htail M) ?_
  exact head_gt_of_lower (Finset.range N) _ _ T
    (fun n hn => head_term_lower_interval b c cL cU hL0 hcL hcU k n (hk n (Finset.mem_range.1 hn))) hcert

#print axioms cert_series_pos
