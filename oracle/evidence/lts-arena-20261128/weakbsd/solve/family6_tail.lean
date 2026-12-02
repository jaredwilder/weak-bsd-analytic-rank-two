

/-- THE GAP, point-free: the point conjunct is discharged for every n by EnR.En_point_of_y_ne. What remains per
    n ≡ 5 mod 8: the theta kernel facts, the numeric head/tail certificate, the 2-descent count ≤ 15. -/
theorem En_data_gap6 (W : WeierstrassCurve ℚ) (n : ℕ) (hW : W = ⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩) (hn : Squarefree n)
    (h8 : n % 8 = 5) :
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
        ∫ t in Set.Ioi (1 : ℝ), Real.log t * Real.exp (-(c * ((j + K : ℕ) + 1) * t)) ≤ T) ∧ T < lo ∧
      Nat.card (W.toAffine.Point ⧸ (zsmulAddGroupHom (α := W.toAffine.Point) 2).range) ≤ 15 := by
  sorry

/-- THE FROZEN FAMILY TARGET: weak BSD for y² = x³ − n²x, n squarefree ≡ 5 mod 8, from ANY rational point with
    y ≠ 0 - reduced EXACTLY to En_data_gap6 (kernel, certificate, descent). -/
theorem congruent_family_weakBSD6 (W : WeierstrassCurve ℚ) [Module.Finite ℤ W.toAffine.Point] (n : ℕ)
    (hW : W = ⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩) (hn : Squarefree n) (h8 : n % 8 = 5)
    (x0 y0 : ℚ) (h0 : W.toAffine.Nonsingular x0 y0) (hy0 : y0 ≠ 0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine := by
  have hn0' : n ≠ 0 := by rintro rfl; norm_num at h8
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn0'
  have hv : padicValRat 2 (n : ℚ) = 0 := by
    rw [padicValRat.of_nat]; simp [padicValNat.eq_zero_of_not_dvd (show ¬ 2 ∣ n by omega)]
  obtain ⟨T2, hT, ht⟩ := En_two_torsion W (n : ℚ) hn0 hW
  obtain ⟨Pt, hPt⟩ := EnR.En_point_of_y_ne W (n : ℚ) hW hn0 hv x0 y0 h0 hy0
  obtain ⟨Fr, M, κ, c, d, Gr, K, lo, T, hM, hκ, hc, hd, hcont, hFE, hdec, hser, hGr, hGr1, hmatch, hhead,
    htail, hlt, hq⟩ := En_data_gap6 W n hW hn h8
  exact weakBSD_of_kernel_point W Fr M κ c hM hκ hc Gr hcont hFE hd hdec hser hGr hGr1 hmatch K lo T hhead htail hlt
    T2 hT ht hq Pt hPt

/-- E13: y² = x³ − 169x, the point (−36/25, 1938/125). Weak BSD reduced to En_data_gap6 at n = 13. -/
theorem E13_weakBSD (W : WeierstrassCurve ℚ) [Module.Finite ℤ W.toAffine.Point]
    (hW : W = ⟨0, 0, 0, -(((13 : ℕ) : ℚ) ^ 2), 0⟩) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine := by
  have h0 : W.toAffine.Nonsingular (-36 / 25) (1938 / 125) := by
    subst hW
    rw [WeierstrassCurve.Affine.nonsingular_iff]
    refine ⟨by rw [WeierstrassCurve.Affine.equation_iff]; norm_num, ?_⟩
    left; norm_num
  have hsq : Squarefree (13 : ℕ) := Nat.squarefree_iff_prime_squarefree.mpr (fun p hp h => by
    have h1 : p * p ∣ 13 := h
    have h2 : p ∣ 13 := dvd_trans (dvd_mul_right p p) h1
    have hp13 : p = 13 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h2
    subst hp13; norm_num at h1)
  exact congruent_family_weakBSD6 W 13 hW hsq (by norm_num) _ _ h0 (by norm_num)

#print axioms congruent_family_weakBSD6
#print axioms E13_weakBSD
