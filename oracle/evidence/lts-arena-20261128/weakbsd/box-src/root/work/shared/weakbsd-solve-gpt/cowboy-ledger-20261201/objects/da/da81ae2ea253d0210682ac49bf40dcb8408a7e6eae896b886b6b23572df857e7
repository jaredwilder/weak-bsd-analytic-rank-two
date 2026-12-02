
/-- FAMILY close, any quadratic twist W of a base sequence c by χ: an entire L matching the TWISTED Dirichlet
    series, a finite head-tail certificate at s = 1, and rank 0 give weak BSD. One theorem for every member
    of the congruent-number family with sign +1. -/
theorem weakBSD_of_twist_head_tail (W : WeierstrassCurve ℚ) (χ c : ℕ → ℤ)
    (hcoef : ∀ n : ℕ, W.LFunction n = χ n * c n)
    (L : ℂ → ℂ) (hd : Differentiable ℂ L)
    (hmatchT : ∀ s : ℂ, 3 / 2 < s.re → L s = LSeries (fun n => ((χ n * c n : ℤ) : ℂ)) s)
    (f : ℕ → ℝ) (hf : Summable f) (hL1 : L 1 = ((∑' i, f i : ℝ) : ℂ))
    (N : ℕ) (T : ℝ) (htail : ∀ M, ∑ i ∈ Finset.range M, |f (i + N)| ≤ T)
    (hhead : T < ∑ i ∈ Finset.range N, f i)
    (hr : Module.finrank ℤ W.toAffine.Point = 0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine :=
  weakBSD_of_head_tail W L hd (fun s hs => by rw [hmatchT s hs, LSeries_of_twist W χ c hcoef s])
    f hf hL1 N T htail hhead hr

#print axioms weakBSD_of_twist_head_tail
