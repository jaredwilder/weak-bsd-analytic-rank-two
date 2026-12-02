

/-- THE SHRUNK GAP (per n, kernel facts only): the congruent curve's theta kernel in race normalization with its FE,
    continuity, decay, q-series in W's own coefficients, Mellin match to W's L-series, coefficient bound, and the
    numeric head/tail certificate. No pair, no analytic order, no assembly - all of that is proved. -/
theorem En_kernel_gap (W : WeierstrassCurve ℚ) (n : ℕ) (hW : W = ⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩) (hn : Squarefree n)
    (h4 : n % 4 = 1) (hrank : Module.finrank ℤ W.toAffine.Point = 1) :
    ∃ (Fr : ℝ → ℝ) (M κ c d : ℝ) (Gr : ℂ → ℂ) (K : ℕ) (lo T : ℝ),
      0 < M ∧ κ ≠ 0 ∧ 0 < c ∧ 0 < d ∧ ContinuousOn Fr (Set.Ioi 0) ∧
      (∀ x : ℝ, 0 < x → Fr (1 / x) = -(M * x ^ 2) * Fr (M * x)) ∧
      ((fun x => Fr x) =O[Filter.atTop] (fun x => Real.exp (-d * x))) ∧
      (∀ x : ℝ, 0 < x → Fr x = κ * ∑' k : ℕ, ((W.LFunction (k + 1) : ℤ) : ℝ) *
        Real.exp (-(c / Real.sqrt M * (k + 1) * x))) ∧
      Differentiable ℂ Gr ∧ Gr 1 ≠ 0 ∧
      (∀ s : ℂ, 3 / 2 < s.re → mellin (fun x => (Fr x : ℂ)) s * Gr s = W.toAffine.LSeries s) ∧
      (∀ k : ℕ, |((W.LFunction (k + 1) : ℤ) : ℝ)| ≤ ((k : ℝ) + 1) ^ 2) ∧
      lo ≤ ∑ k ∈ Finset.range K, ((W.LFunction (k + 1) : ℤ) : ℝ) *
        ∫ t in Set.Ioi (1 : ℝ), Real.log t * Real.exp (-(c * (k + 1) * t)) ∧
      (∀ m, ∑ j ∈ Finset.range m, |((W.LFunction (j + K + 1) : ℤ) : ℝ)| *
        ∫ t in Set.Ioi (1 : ℝ), Real.log t * Real.exp (-(c * ((j + K : ℕ) + 1) * t)) ≤ T) ∧ T < lo := by
  sorry

/-- THE FROZEN FAMILY TARGET, rank-one branch, now reduced to En_kernel_gap (kernel facts only). -/
theorem congruent_family_weakBSD_rank_one' (W : WeierstrassCurve ℚ) (n : ℕ)
    (hW : W = ⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩) (hn : Squarefree n) (h4 : n % 4 = 1)
    (hrank : Module.finrank ℤ W.toAffine.Point = 1) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine := by
  obtain ⟨Fr, M, κ, c, d, Gr, K, lo, T, hM, hκ, hc, hd, hcont, hFE, hdec, hser, hGr, hGr1, hmatch, ha, hhead, htail,
    hlt⟩ := En_kernel_gap W n hW hn h4 hrank
  exact weakBSD_of_kernel_cert W Fr M κ c hM hκ hc Gr hcont hFE hd hdec hser hGr hGr1 hmatch ha K lo T hhead htail hlt
    hrank

#print axioms congruent_family_weakBSD_rank_one'
