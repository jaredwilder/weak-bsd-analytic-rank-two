

/-- THE GAP for E13, shrunk to the analytic half: theta kernel facts + numeric head/tail certificate.
    (2-torsion: En_two_torsion; point: EnR.En_point_of_y_ne; descent: E13_descent_bound15 - all CLEAN.) -/
theorem E13_kernel_cert (W : WeierstrassCurve ℚ) (hW : W = ⟨0, 0, 0, -169, 0⟩) :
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

/-- WEAK BSD FOR E13 (y² = x³ − 169x), reduced EXACTLY to E13_kernel_cert. -/
theorem E13_weakBSD7 (W : WeierstrassCurve ℚ) [Module.Finite ℤ W.toAffine.Point]
    (hW : W = ⟨0, 0, 0, -169, 0⟩) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine := by
  have hW' : W = ⟨0, 0, 0, -(((13 : ℕ) : ℚ) ^ 2), 0⟩ := by rw [hW]; norm_num
  have hn0 : (((13 : ℕ) : ℚ)) ≠ 0 := by norm_num
  have hv : padicValRat 2 (((13 : ℕ) : ℚ)) = 0 := by
    rw [padicValRat.of_nat]; simp [padicValNat.eq_zero_of_not_dvd (show ¬ 2 ∣ 13 by norm_num)]
  obtain ⟨T2, hT, ht⟩ := En_two_torsion W _ hn0 hW'
  have h0 : W.toAffine.Nonsingular (-36 / 25) (1938 / 125) := by
    subst hW
    rw [WeierstrassCurve.Affine.nonsingular_iff]
    refine ⟨by rw [WeierstrassCurve.Affine.equation_iff]; norm_num, ?_⟩
    left; norm_num
  obtain ⟨Pt, hPt⟩ := EnR.En_point_of_y_ne W _ hW' hn0 hv _ _ h0 (by norm_num)
  have hq : Nat.card (W.toAffine.Point ⧸ (zsmulAddGroupHom (α := W.toAffine.Point) 2).range) ≤ 15 := by
    subst hW; exact E13_descent_bound15
  obtain ⟨Fr, M, κ, c, d, Gr, K, lo, T, hM, hκ, hc, hd, hcont, hFE, hdec, hser, hGr, hGr1, hmatch, hhead,
    htail, hlt⟩ := E13_kernel_cert W hW
  exact weakBSD_of_kernel_point W Fr M κ c hM hκ hc Gr hcont hFE hd hdec hser hGr hGr1 hmatch K lo T hhead htail hlt
    T2 hT ht hq Pt hPt

#print axioms E13_weakBSD7
