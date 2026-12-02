import Mathlib

/-- hhead from rational lower bounds, any index set: if every head term dominates a computable lower bound and
    the bounds already beat T, the head beats T. Turns the L(1) certificate into rational arithmetic. -/
theorem head_gt_of_lower {ι : Type*} (S : Finset ι) (f lo : ι → ℝ) (T : ℝ)
    (hlo : ∀ i ∈ S, lo i ≤ f i) (hT : T < ∑ i ∈ S, lo i) : T < ∑ i ∈ S, f i := by
  have h := Finset.sum_le_sum hlo
  linarith

#print axioms head_gt_of_lower
