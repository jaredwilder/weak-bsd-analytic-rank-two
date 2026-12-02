import Mathlib

open MeasureTheory Set

/-- GAP engine for L(1) ≠ 0 of ANY weighted block sum (Lam9 = Σ W9_i · mellin blkK_i): if the weighted
    kernel Σ w_i f_i is positive on (0,∞), the weighted integral at s = 1 is positive.
    (Measured: the E9 twisted kernel e^{2πy} f(iy) stays ≥ 1 on [1/√288, ∞); the FE covers (0, 1/√288].) -/
theorem weighted_integral_pos {ι : Type*} (S : Finset ι) (w : ι → ℝ) (f : ι → ℝ → ℝ)
    (hi : ∀ i ∈ S, IntegrableOn (f i) (Ioi 0))
    (hpos : ∀ x : ℝ, 0 < x → 0 < ∑ i ∈ S, w i * f i x) :
    0 < ∑ i ∈ S, w i * ∫ x in Ioi (0 : ℝ), f i x := by
  have hsum : ∑ i ∈ S, w i * ∫ x in Ioi (0 : ℝ), f i x = ∫ x in Ioi (0 : ℝ), ∑ i ∈ S, w i * f i x := by
    rw [integral_finset_sum S (fun i hiS => (hi i hiS).const_mul (w i))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_const_mul]
  have hint : IntegrableOn (fun x => ∑ i ∈ S, w i * f i x) (Ioi 0) :=
    integrable_finset_sum S (fun i hiS => (hi i hiS).const_mul (w i))
  rw [hsum]
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi (fun x hx => (hpos x hx).le)) hint).mpr ?_
  have : Function.support (fun x => ∑ i ∈ S, w i * f i x) ∩ Ioi 0 = Ioi 0 := by
    ext x; simp only [mem_inter_iff, Function.mem_support, mem_Ioi]
    exact ⟨fun h => h.2, fun h => ⟨(hpos x h).ne', h⟩⟩
  rw [this, Real.volume_Ioi]; exact ENNReal.zero_lt_top

#print axioms weighted_integral_pos
