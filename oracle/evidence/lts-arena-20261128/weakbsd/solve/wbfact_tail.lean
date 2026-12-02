

/-- THE FACTORED TEMPLATE (the shape that closed y^2 = x^3 - 9x), any curve W over ℚ: if the weighted block kernel
    equals A·B + C·E with all four factors positive on (0,∞), plus Λ·G = L-series, G 1 ≠ 0, Λ 1 = the weighted block
    integral and rank 0, then WeakBSD. Per curve: one kernel identity + four sign facts. -/
theorem weakBSD_of_factored_blocks (W : WeierstrassCurve ℚ) (Λ G : ℂ → ℂ)
    (hΛ : Differentiable ℂ Λ) (hGd : Differentiable ℂ G)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → Λ s * G s = W.toAffine.LSeries s) (hG : G 1 ≠ 0)
    {ι : Type*} (S : Finset ι) (w : ι → ℝ) (g : ι → ℝ → ℝ)
    (hi : ∀ i ∈ S, MeasureTheory.IntegrableOn (g i) (Set.Ioi 0))
    (A B C E : ℝ → ℝ)
    (hid : ∀ x : ℝ, 0 < x → ∑ i ∈ S, w i * g i x = A x * B x + C x * E x)
    (hA : ∀ x : ℝ, 0 < x → 0 < A x) (hB : ∀ x : ℝ, 0 < x → 0 < B x)
    (hC : ∀ x : ℝ, 0 < x → 0 < C x) (hE : ∀ x : ℝ, 0 < x → 0 < E x)
    (hval : Λ 1 = ((∑ i ∈ S, w i * ∫ x in Set.Ioi (0 : ℝ), g i x : ℝ) : ℂ))
    (hr : Module.finrank ℤ W.toAffine.Point = 0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine :=
  weakBSD_of_positive_blocks W Λ G hΛ hGd hmatch hG S w g hi
    (fun x hx => by
      rw [hid x hx]
      exact add_pos (mul_pos (hA x hx) (hB x hx)) (mul_pos (hC x hx) (hE x hx)))
    hval hr

#print axioms weakBSD_of_factored_blocks
