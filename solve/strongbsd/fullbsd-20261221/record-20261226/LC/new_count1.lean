/-- LC21: the torus value at the half period is a root of the curve's 2-torsion cubic over ℝ. -/
theorem turning_value_is_root (C : WeierstrassCurve ℚ) (τ : UpperHalfPlane)
    (hCE : (C.map (algebraMap ℚ ℂ)).IsElliptic)
    (σ : (OAI.NumberTheory.Transcendence.Modularity.EC.Short τ).Iso (@OAI.NumberTheory.Transcendence.Modularity.EC.mk ℂ _ (C.map (algebraMap ℚ ℂ)) hCE))
    (M : PeriodPair) (hMs : OAI.NumberTheory.Transcendence.MixedTate.Elliptic.LatticeScale (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ) M (((σ.c.u : ℂˣ) : ℂ))⁻¹)
    (a : ℝ) (ha : 0 < a) (hcyc : ∀ x : ℝ, (x : ℂ) ∈ M.lattice ↔ ∃ n : ℤ, x = n * a)
    (φ : ℚ →+* ℝ) :
    Polynomial.eval ((fun s : ℝ => (((σ.c.u : ℂˣ) : ℂ) ^ 2 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassP (((σ.c.u : ℂˣ) : ℂ) * (s : ℂ)) + σ.c.r).re) (a / 2)) (C.map φ).Ψ₂Sq = 0 := by
  have hoffa : ((σ.c.u : ℂˣ) : ℂ) * ((a / 2 : ℝ) : ℂ) ∉ (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).lattice :=
    (off_curve_lattice C τ hCE σ M hMs ((a / 2 : ℝ) : ℂ)).not.mpr
      (no_real_period_below M a ha hcyc (a / 2) (by linarith) (by linarith))
  obtain ⟨-, h2⟩ := torus_real_ode C τ hCE σ φ (a / 2) hoffa
  have hmem : 2 * ((a / 2 : ℝ) : ℂ) ∈ M.lattice := by
    have e : 2 * ((a / 2 : ℝ) : ℂ) = (a : ℂ) := by push_cast; ring
    rw [e]; exact (hcyc a).mpr ⟨1, by simp⟩
  have hturn : (((σ.c.u : ℂˣ) : ℂ) ^ 3 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).derivWeierstrassP (((σ.c.u : ℂˣ) : ℂ) * ((a / 2 : ℝ) : ℂ))) = 0 :=
    (torus_turning C τ hCE σ ((a / 2 : ℝ) : ℂ)).mpr
      ((turning_curve_lattice C τ hCE σ M hMs ((a / 2 : ℝ) : ℂ)).mpr hmem)
  rw [hturn] at h2
  simpa using h2.symm

/-- LC21: the 2-torsion cubic is positive everywhere above the torus value at the half period, so that value is the
LARGEST real root. (The torus coordinate runs continuously from +∞ down to it, and Ψ₂Sq(X) = X'² > 0 on the way.) -/
theorem psi_pos_above (C : WeierstrassCurve ℚ) (τ : UpperHalfPlane)
    (hCE : (C.map (algebraMap ℚ ℂ)).IsElliptic)
    (σ : (OAI.NumberTheory.Transcendence.Modularity.EC.Short τ).Iso (@OAI.NumberTheory.Transcendence.Modularity.EC.mk ℂ _ (C.map (algebraMap ℚ ℂ)) hCE))
    (M : PeriodPair) (hMs : OAI.NumberTheory.Transcendence.MixedTate.Elliptic.LatticeScale (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ) M (((σ.c.u : ℂˣ) : ℂ))⁻¹)
    (a : ℝ) (ha : 0 < a) (hcyc : ∀ x : ℝ, (x : ℂ) ∈ M.lattice ↔ ∃ n : ℤ, x = n * a)
    (φ : ℚ →+* ℝ) (x : ℝ) (hx : (fun s : ℝ => (((σ.c.u : ℂˣ) : ℂ) ^ 2 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassP (((σ.c.u : ℂˣ) : ℂ) * (s : ℂ)) + σ.c.r).re) (a / 2) < x) :
    0 < Polynomial.eval x (C.map φ).Ψ₂Sq := by
  have hoff : ∀ t : ℝ, 0 < t → t ≤ a / 2 → ((σ.c.u : ℂˣ) : ℂ) * (t : ℂ) ∉ (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).lattice := fun t ht hta =>
    (off_curve_lattice C τ hCE σ M hMs (t : ℂ)).not.mpr
      (no_real_period_below M a ha hcyc t ht (by linarith))
  have hcont : ∀ t : ℝ, 0 < t → t ≤ a / 2 → ContinuousAt (fun s : ℝ => (((σ.c.u : ℂˣ) : ℂ) ^ 2 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassP (((σ.c.u : ℂˣ) : ℂ) * (s : ℂ)) + σ.c.r).re) t := fun t ht hta =>
    (real_branch _ _ t (torus_ode C τ hCE σ (t : ℂ) (hoff t ht hta)).1
      (Filter.Eventually.of_forall (fun s => torus_real C τ hCE σ s))).1.continuousAt
  have htop := torus_tendsto_atTop C τ hCE σ
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), x ≤ (fun s : ℝ => (((σ.c.u : ℂˣ) : ℂ) ^ 2 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassP (((σ.c.u : ℂˣ) : ℂ) * (s : ℂ)) + σ.c.r).re) t :=
    htop.eventually (Filter.eventually_ge_atTop x)
  have hev2 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t ∈ Set.Ioo (0 : ℝ) (a / 2) := by
    first
      | exact Ioo_mem_nhdsGT (by linarith)
      | exact Ioo_mem_nhdsWithin_Ioi' (by linarith)
  obtain ⟨t1, ht1x, ht1⟩ := (hev.and hev2).exists
  have hcontOn : ContinuousOn (fun s : ℝ => (((σ.c.u : ℂˣ) : ℂ) ^ 2 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassP (((σ.c.u : ℂˣ) : ℂ) * (s : ℂ)) + σ.c.r).re) (Set.Icc t1 (a / 2)) := fun t ht =>
    (hcont t (lt_of_lt_of_le ht1.1 ht.1) ht.2).continuousWithinAt
  have hivt := intermediate_value_Icc' (le_of_lt ht1.2) hcontOn
  obtain ⟨t, ht, hxt⟩ := hivt ⟨le_of_lt hx, ht1x⟩
  have htlt : t < a / 2 := by
    rcases lt_or_eq_of_le ht.2 with h | h
    · exact h
    · exfalso
      rw [h] at hxt
      linarith
  have ht0 : 0 < t := lt_of_lt_of_le ht1.1 ht.1
  obtain ⟨hofft, hd0⟩ := no_turning_before_half C τ hCE σ M hMs a ha hcyc t ht0 htlt
  obtain ⟨-, hsq⟩ := torus_real_ode C τ hCE σ φ t hofft
  have hxt' : (((σ.c.u : ℂˣ) : ℂ) ^ 2 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassP (((σ.c.u : ℂˣ) : ℂ) * (t : ℂ)) + σ.c.r).re = x := hxt
  rw [hxt'] at hsq
  rw [← hsq]
  positivity
