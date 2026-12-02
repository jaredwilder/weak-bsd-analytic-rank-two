
/-- Weak BSD from a FINITE certificate, any curve: entire L matching the L-series, L(1) written as a real
    summable series whose finite head beats its absolute tail bound, and rank 0. -/
theorem weakBSD_of_head_tail (W : WeierstrassCurve ℚ) (L : ℂ → ℂ) (hd : Differentiable ℂ L)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → L s = W.toAffine.LSeries s)
    (f : ℕ → ℝ) (hf : Summable f) (hL1 : L 1 = ((∑' i, f i : ℝ) : ℂ))
    (N : ℕ) (T : ℝ) (htail : ∀ M, ∑ i ∈ Finset.range M, |f (i + N)| ≤ T)
    (hhead : T < ∑ i ∈ Finset.range N, f i)
    (hr : Module.finrank ℤ W.toAffine.Point = 0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine := by
  refine weakBSD_of_entire_ne W L hd hmatch ?_ hr
  rw [hL1]
  exact_mod_cast (tsum_pos_of_head_tail f hf N T htail hhead).ne'

#print axioms weakBSD_of_head_tail
