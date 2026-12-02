
/-- THE CLOSE MACHINE, any quadratic twist W of c by χ: entire L matching the twisted series, L(1) equal to the
    rapidly-decaying series Σ b n e^{-cn}, a RATIONAL certificate (interval for c, k, N, T), and rank 0
    give weak BSD. Everything left per curve is arithmetic + the normalized L. -/
theorem weakBSD_of_rational_cert (W : WeierstrassCurve ℚ) (χ cf : ℕ → ℤ)
    (hcoef : ∀ n : ℕ, W.LFunction n = χ n * cf n)
    (L : ℂ → ℂ) (hd : Differentiable ℂ L)
    (hmatchT : ∀ s : ℂ, 3 / 2 < s.re → L s = LSeries (fun n => ((χ n * cf n : ℤ) : ℂ)) s)
    (b : ℕ → ℝ) (c cL cU : ℝ) (hL0 : 0 ≤ cL) (hcL : cL ≤ c) (hcU : c ≤ cU)
    (hs : Summable (fun n => b n * Real.exp (-(c * n))))
    (hL1 : L 1 = ((∑' n, b n * Real.exp (-(c * n)) : ℝ) : ℂ))
    (N k : ℕ) (hk : ∀ n < N, cU * n ≤ k) (T : ℝ)
    (htail : ∀ M, ∑ i ∈ Finset.range M, |b (i + N) * Real.exp (-(c * ((i + N : ℕ) : ℝ)))| ≤ T)
    (hcert : T < ∑ n ∈ Finset.range N,
        (if 0 ≤ b n then b n * (1 - cU * n / k) ^ k else b n * (1 + cL * n)⁻¹))
    (hr : Module.finrank ℤ W.toAffine.Point = 0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine := by
  refine weakBSD_of_entire_ne W L hd (fun s hs' => by rw [hmatchT s hs', LSeries_of_twist W χ cf hcoef s]) ?_ hr
  rw [hL1]
  exact_mod_cast (cert_series_pos b c cL cU hL0 hcL hcU hs N k hk T htail hcert).ne'

#print axioms weakBSD_of_rational_cert
