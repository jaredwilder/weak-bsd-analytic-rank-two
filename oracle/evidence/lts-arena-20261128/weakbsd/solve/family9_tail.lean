

/-- THE GAP, now ONLY the analytic half for every n ≡ 5 mod 8: theta kernel facts + head/tail certificate.
    (Point: EnR.En_point_of_y_ne, general. 2-torsion: En_two_torsion, general. Descent ≤ 15: per-n by
    descn/build_n.py, CLEAN at n = 13, 29, 37, supplied as hypothesis hq.) -/
theorem En_kernel_cert_gap (W : WeierstrassCurve ℚ) (n : ℕ) (hW : W = ⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩)
    (hn : Squarefree n) (h8 : n % 8 = 5) :
    ∃ (Fr : ℝ → ℝ) (M κ c d : ℝ) (Gr : ℂ → ℂ) (K : ℕ) (lo T : ℝ),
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
        ∫ t in Set.Ioi (1 : ℝ), Real.log t * Real.exp (-(c * ((j + K : ℕ) + 1) * t)) ≤ T) ∧ T < lo := by
  sorry

/-- THE FROZEN FAMILY TARGET, final reduction: weak BSD for y² = x³ − n²x (n squarefree ≡ 5 mod 8) from a
    rational point with y ≠ 0 and the descent count - reduced EXACTLY to En_kernel_cert_gap. -/
theorem congruent_family_weakBSD9 (W : WeierstrassCurve ℚ) [Module.Finite ℤ W.toAffine.Point] (n : ℕ)
    (hW : W = ⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩) (hn : Squarefree n) (h8 : n % 8 = 5)
    (x0 y0 : ℚ) (h0 : W.toAffine.Nonsingular x0 y0) (hy0 : y0 ≠ 0)
    (hq : Nat.card (W.toAffine.Point ⧸ (zsmulAddGroupHom (α := W.toAffine.Point) 2).range) ≤ 15) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine := by
  have hn0' : n ≠ 0 := by rintro rfl; norm_num at h8
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn0'
  have hv : padicValRat 2 (n : ℚ) = 0 := by
    rw [padicValRat.of_nat]; simp [padicValNat.eq_zero_of_not_dvd (show ¬ 2 ∣ n by omega)]
  obtain ⟨T2, hT, ht⟩ := En_two_torsion W (n : ℚ) hn0 hW
  obtain ⟨Pt, hPt⟩ := EnR.En_point_of_y_ne W (n : ℚ) hW hn0 hv x0 y0 h0 hy0
  obtain ⟨Fr, M, κ, c, d, Gr, K, lo, T, hM, hκ, hc, hd, hcont, hFE, hdec, hser, hGr, hGr1, hmatch, hhead,
    htail, hlt⟩ := En_kernel_cert_gap W n hW hn h8
  exact weakBSD_of_kernel_point W Fr M κ c hM hκ hc Gr hcont hFE hd hdec hser hGr hGr1 hmatch K lo T hhead htail hlt
    T2 hT ht hq Pt hPt

#print axioms congruent_family_weakBSD9
