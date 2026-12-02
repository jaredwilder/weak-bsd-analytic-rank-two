

/-- NEXT-CURVE CLOSE TEMPLATE, any W over ℚ: the factored template with its hardest factor (the D-type theta difference)
    given only TERMWISE: B x = Σ' (u x n - 2 v x n) with 0 ≤ 2 v x n < u x n. Per curve: kernel identity, three
    positive factors, a termwise pairing, Λ·G = L-series, G 1 ≠ 0, rank 0 ⇒ WeakBSD. -/
theorem weakBSD_of_paired_factors (W : WeierstrassCurve ℚ) (Λ G : ℂ → ℂ)
    (hΛ : Differentiable ℂ Λ) (hGd : Differentiable ℂ G)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → Λ s * G s = W.toAffine.LSeries s) (hG : G 1 ≠ 0)
    {ι : Type*} (S : Finset ι) (w : ι → ℝ) (g : ι → ℝ → ℝ)
    (hi : ∀ i ∈ S, MeasureTheory.IntegrableOn (g i) (Set.Ioi 0))
    (A C E : ℝ → ℝ) (u v : ℝ → ℕ → ℝ)
    (hid : ∀ x : ℝ, 0 < x →
      ∑ i ∈ S, w i * g i x = A x * (∑' n, (u x n - 2 * v x n)) + C x * E x)
    (hA : ∀ x : ℝ, 0 < x → 0 < A x)
    (hv : ∀ x : ℝ, 0 < x → ∀ n, 0 ≤ v x n) (huv : ∀ x : ℝ, 0 < x → ∀ n, 2 * v x n < u x n)
    (hu : ∀ x : ℝ, 0 < x → Summable (u x)) (hvs : ∀ x : ℝ, 0 < x → Summable (v x))
    (hC : ∀ x : ℝ, 0 < x → 0 < C x) (hE : ∀ x : ℝ, 0 < x → 0 < E x)
    (hval : Λ 1 = ((∑ i ∈ S, w i * ∫ x in Set.Ioi (0 : ℝ), g i x : ℝ) : ℂ))
    (hr : Module.finrank ℤ W.toAffine.Point = 0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine :=
  weakBSD_of_factored_blocks W Λ G hΛ hGd hmatch hG S w g hi A (fun x => ∑' n, (u x n - 2 * v x n)) C E
    hid hA (fun x hx => tsum_pair_pos (u x) (v x) (hv x hx) (huv x hx) (hu x hx) (hvs x hx)) hC hE hval hr

#print axioms weakBSD_of_paired_factors
