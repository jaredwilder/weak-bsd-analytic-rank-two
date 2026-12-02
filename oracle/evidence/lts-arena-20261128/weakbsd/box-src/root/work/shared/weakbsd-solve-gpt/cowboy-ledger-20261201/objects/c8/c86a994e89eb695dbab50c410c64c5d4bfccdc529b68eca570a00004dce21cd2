import Mathlib

open Finset

/-- GAP-1 engine for sign-changing (twisted) kernels: a block sum is nonzero, indeed positive, as soon as the
    blocks with χ = +1 (nonnegative values) dominate the absolute total of the χ = -1 blocks. -/
theorem sum_pos_of_dominant {ι : Type*} (S : Finset ι) (z : ι → ℝ) (P : ι → Prop) [DecidablePred P]
    (hdom : ∑ i ∈ S.filter (fun i => ¬ P i), |z i| < ∑ i ∈ S.filter P, z i) :
    0 < ∑ i ∈ S, z i := by
  rw [← Finset.sum_filter_add_sum_filter_not S P]
  have h : -(∑ i ∈ S.filter (fun i => ¬ P i), |z i|) ≤ ∑ i ∈ S.filter (fun i => ¬ P i), z i := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum (fun i _ => neg_abs_le (z i))
  linarith

#print axioms sum_pos_of_dominant
