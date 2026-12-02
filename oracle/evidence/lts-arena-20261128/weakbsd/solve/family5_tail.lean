

/-- THE GAP, root-number corrected (peer bug report: squarefree n ≡ 1 mod 8 has root number +1, so rank-one data
    cannot exist there; n ≡ 5 mod 8 has root number -1). Per n: theta kernel facts, numeric head/tail certificate,
    2-descent count ≤ 15, one point of infinite order. -/
theorem En_data_gap5 (W : WeierstrassCurve ℚ) (n : ℕ) (hW : W = ⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩) (hn : Squarefree n)
    (h8 : n % 8 = 5) :
    ∃ (Fr : ℝ → ℝ) (M κ c d : ℝ) (Gr : ℂ → ℂ) (K : ℕ) (lo T : ℝ) (Pt : W.toAffine.Point),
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
      Nat.card (W.toAffine.Point ⧸ (zsmulAddGroupHom (α := W.toAffine.Point) 2).range) ≤ 15 ∧
      (∀ z : ℤ, z ≠ 0 → z • Pt ≠ 0) := by
  sorry

/-- THE FROZEN FAMILY TARGET, root-number corrected: weak BSD for every congruent curve y² = x³ - n²x with
    n squarefree, n ≡ 5 mod 8 (infinitely many n), reduced EXACTLY to En_data_gap5. -/
theorem congruent_family_weakBSD5 (W : WeierstrassCurve ℚ) [Module.Finite ℤ W.toAffine.Point] (n : ℕ)
    (hW : W = ⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩) (hn : Squarefree n) (h8 : n % 8 = 5) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine := by
  have hn0 : (n : ℚ) ≠ 0 := by
    have : n ≠ 0 := by rintro rfl; norm_num at h8
    exact_mod_cast this
  obtain ⟨T2, hT, ht⟩ := En_two_torsion W (n : ℚ) hn0 hW
  obtain ⟨Fr, M, κ, c, d, Gr, K, lo, T, Pt, hM, hκ, hc, hd, hcont, hFE, hdec, hser, hGr, hGr1, hmatch, hhead,
    htail, hlt, hq, hPt⟩ := En_data_gap5 W n hW hn h8
  exact weakBSD_of_kernel_point W Fr M κ c hM hκ hc Gr hcont hFE hd hdec hser hGr hGr1 hmatch K lo T hhead htail hlt
    T2 hT ht hq Pt hPt

/-- E5 sits in the corrected family: 5 is squarefree and 5 % 8 = 5 (the closed instance is a member). -/
theorem five_in_family5 : Squarefree (5 : ℕ) ∧ (5 : ℕ) % 8 = 5 :=
  ⟨Nat.squarefree_iff_prime_squarefree.mpr (fun p hp h => by
    have h1 : p * p ∣ 5 := h
    have h2 : p ∣ 5 := dvd_trans (dvd_mul_right p p) h1
    have hp5 : p = 5 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h2
    subst hp5; norm_num at h1), by norm_num⟩

#print axioms congruent_family_weakBSD5
#print axioms five_in_family5
