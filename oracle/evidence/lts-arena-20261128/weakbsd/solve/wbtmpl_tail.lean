

/-- THE WEAK-BSD TEMPLATE both closes run on, any curve W over ℚ: an entire factor Λ·G matching the L-series past
    Re s = 3/2, G 1 ≠ 0, Λ 1 equal to a real weighted block integral whose weighted kernel is positive on (0,∞),
    and rank 0 ⇒ WeakBSD. Per curve the only inputs are its blocks and their positivity. -/
theorem weakBSD_of_positive_blocks (W : WeierstrassCurve ℚ) (Λ G : ℂ → ℂ)
    (hΛ : Differentiable ℂ Λ) (hGd : Differentiable ℂ G)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → Λ s * G s = W.toAffine.LSeries s) (hG : G 1 ≠ 0)
    {ι : Type*} (S : Finset ι) (w : ι → ℝ) (g : ι → ℝ → ℝ)
    (hi : ∀ i ∈ S, MeasureTheory.IntegrableOn (g i) (Set.Ioi 0))
    (hpos : ∀ x : ℝ, 0 < x → 0 < ∑ i ∈ S, w i * g i x)
    (hval : Λ 1 = ((∑ i ∈ S, w i * ∫ x in Set.Ioi (0 : ℝ), g i x : ℝ) : ℂ))
    (hr : Module.finrank ℤ W.toAffine.Point = 0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine := by
  have hreal : 0 < ∑ i ∈ S, w i * ∫ x in Set.Ioi (0 : ℝ), g i x := E9G.weighted_integral_pos S w g hi hpos
  have hΛ1 : Λ 1 ≠ 0 := by
    rw [hval]; exact_mod_cast hreal.ne'
  exact weakBSD_of_entire_ne' W (fun s => Λ s * G s) (hΛ.mul hGd) hmatch (mul_ne_zero hΛ1 hG) hr

#print axioms weakBSD_of_positive_blocks
