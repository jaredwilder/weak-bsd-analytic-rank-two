

/-- THE GAP (precise, per n): for the congruent curve W = y² = x³ - n²x with n squarefree, n ≡ 1 mod 4, of analytic
    root number -1, the theta-block self-dual pair matching W's L-series, its kernel FE / integrability / q-series in
    W's own coefficients, the coefficient bound, and a numeric head/tail certificate. (For n = 5 every component is
    kernel-CLEAN: race fin.lean.) -/
theorem En_pair_gap (W : WeierstrassCurve ℚ) (n : ℕ) (hW : W = ⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩) (hn : Squarefree n)
    (h4 : n % 4 = 1) (hrank : Module.finrank ℤ W.toAffine.Point = 1) :
    ∃ (P : WeakFEPair ℂ) (G : ℂ → ℂ) (F : ℝ → ℝ) (c : ℝ) (K : ℕ) (lo T : ℝ),
      P.g = P.f ∧ P.f₀ = 0 ∧ P.g₀ = 0 ∧ P.k = 2 ∧ P.ε = -1 ∧ Differentiable ℂ G ∧ G 1 ≠ 0 ∧
      (∀ s : ℂ, 3 / 2 < s.re → P.Λ s * G s = W.toAffine.LSeries s) ∧ (∀ x, P.f x = (F x : ℂ)) ∧
      (∀ x : ℝ, 0 < x → F (1 / x) = -(x ^ 2) * F x) ∧
      MeasureTheory.IntegrableOn (fun t => Real.log t * F t) (Set.Ioi 0) ∧ 0 < c ∧
      (∀ k : ℕ, |((W.LFunction (k + 1) : ℤ) : ℝ)| ≤ ((k : ℝ) + 1) ^ 2) ∧
      (∀ t : ℝ, 1 < t → F t = ∑' k : ℕ, ((W.LFunction (k + 1) : ℤ) : ℝ) * Real.exp (-(c * (k + 1) * t))) ∧
      lo ≤ ∑ k ∈ Finset.range K, ((W.LFunction (k + 1) : ℤ) : ℝ) *
        ∫ t in Set.Ioi (1 : ℝ), Real.log t * Real.exp (-(c * (k + 1) * t)) ∧
      (∀ M, ∑ m ∈ Finset.range M, |((W.LFunction (m + K + 1) : ℤ) : ℝ)| *
        ∫ t in Set.Ioi (1 : ℝ), Real.log t * Real.exp (-(c * ((m + K : ℕ) + 1) * t)) ≤ T) ∧ T < lo := by
  sorry

/-- THE FROZEN FAMILY TARGET (rank-one branch): weak BSD for every rank-one congruent curve y² = x³ - n²x,
    n squarefree ≡ 1 mod 4, reduced EXACTLY to En_pair_gap. -/
theorem congruent_family_weakBSD_rank_one (W : WeierstrassCurve ℚ) (n : ℕ)
    (hW : W = ⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩) (hn : Squarefree n) (h4 : n % 4 = 1)
    (hrank : Module.finrank ℤ W.toAffine.Point = 1) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine := by
  obtain ⟨P, G, F, c, K, lo, T, hfg, h0, hg, hk, he, hG, hG1, hmatch, hF, hFE, hint, hc, ha, hser, hhead, htail, hlt⟩ :=
    En_pair_gap W n hW hn h4 hrank
  exact weakBSD_of_T_cert W P G hfg h0 hg hk he hG hG1 hmatch F hF hFE hint c hc ha hser K lo T hhead htail hlt hrank

#print axioms congruent_family_weakBSD_rank_one
