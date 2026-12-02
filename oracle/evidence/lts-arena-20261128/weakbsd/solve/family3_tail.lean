

/-- THE GAP (per n, no rank, no coefficient bound): the congruent curve's theta kernel facts, its numeric head/tail
    certificate, full 2-torsion, the 2-descent count ≤ 15 and one point of infinite order. -/
theorem En_data_gap (W : WeierstrassCurve ℚ) (n : ℕ) (hW : W = ⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩) (hn : Squarefree n)
    (h4 : n % 4 = 1) (hroot : True) :
    ∃ (Fr : ℝ → ℝ) (M κ c d : ℝ) (Gr : ℂ → ℂ) (K : ℕ) (lo T : ℝ) (T2 : Finset W.toAffine.Point)
      (Pt : W.toAffine.Point),
      0 < M ∧ κ ≠ 0 ∧ 0 < c ∧ 0 < d ∧ ContinuousOn Fr (Set.Ioi 0) ∧
      (∀ x : ℝ, 0 < x → Fr (1 / x) = -(M * x ^ 2) * Fr (M * x)) ∧
      ((fun x => Fr x) =O[Filter.atTop] (fun x => Real.exp (-d * x))) ∧
      (∀ x : ℝ, 0 < x → Fr x = κ * ∑' k : ℕ, ((W.LFunction (k + 1) : ℤ) : ℝ) *
        Real.exp (-(c / Real.sqrt M * (k + 1) * x))) ∧
      Differentiable ℂ Gr ∧ Gr 1 ≠ 0 ∧
      (∀ s : ℂ, 3 / 2 < s.re → mellin (fun x => (Fr x : ℂ)) s * Gr s = W.toAffine.LSeries s) ∧
      lo ≤ ∑ k ∈ Finset.range K, ((W.LFunction (k + 1) : ℤ) : ℝ) *
        ∫ t in Set.Ioi (1 : ℝ), Real.log t * Real.exp (-(c * (k + 1) * t)) ∧
      (∀ m, ∑ j ∈ Finset.range m, |((W.LFunction (j + K + 1) : ℤ) : ℝ)| *
        ∫ t in Set.Ioi (1 : ℝ), Real.log t * Real.exp (-(c * ((j + K : ℕ) + 1) * t)) ≤ T) ∧ T < lo ∧
      T2.card = 4 ∧ (∀ t ∈ T2, (2 : ℤ) • t = 0) ∧
      Nat.card (W.toAffine.Point ⧸ (zsmulAddGroupHom (α := W.toAffine.Point) 2).range) ≤ 15 ∧
      (∀ z : ℤ, z ≠ 0 → z • Pt ≠ 0) := by
  sorry

/-- THE FROZEN FAMILY TARGET, no rank hypothesis: weak BSD for the rank-one congruent curves y² = x³ - n²x
    (n squarefree ≡ 1 mod 4), reduced EXACTLY to En_data_gap. -/
theorem congruent_family_weakBSD (W : WeierstrassCurve ℚ) [Module.Finite ℤ W.toAffine.Point] (n : ℕ)
    (hW : W = ⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩) (hn : Squarefree n) (h4 : n % 4 = 1) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine := by
  obtain ⟨Fr, M, κ, c, d, Gr, K, lo, T, T2, Pt, hM, hκ, hc, hd, hcont, hFE, hdec, hser, hGr, hGr1, hmatch, hhead,
    htail, hlt, hT, ht, hq, hPt⟩ := En_data_gap W n hW hn h4 trivial
  exact weakBSD_of_kernel_point W Fr M κ c hM hκ hc Gr hcont hFE hd hdec hser hGr hGr1 hmatch K lo T hhead htail hlt
    T2 hT ht hq Pt hPt

#print axioms congruent_family_weakBSD
