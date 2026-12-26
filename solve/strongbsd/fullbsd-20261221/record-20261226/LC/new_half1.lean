/-- LC19: strictly between 0 and the smallest positive real period there is no real period. -/
theorem no_real_period_below (M : PeriodPair) (a : ℝ) (ha : 0 < a)
    (hcyc : ∀ x : ℝ, (x : ℂ) ∈ M.lattice ↔ ∃ n : ℤ, x = n * a) (t : ℝ) (ht : 0 < t) (hta : t < a) :
    (t : ℂ) ∉ M.lattice := by
  intro h
  obtain ⟨n, hn⟩ := (hcyc t).mp h
  have hna : (0 : ℝ) < n * a := hn ▸ ht
  have hn0 : (0 : ℝ) < n := by
    by_contra hc
    push_neg at hc
    nlinarith
  have hn1 : (1 : ℝ) ≤ n := by
    have h1 : (0 : ℤ) < n := by exact_mod_cast hn0
    exact_mod_cast (Int.add_one_le_iff.mpr h1)
  nlinarith

/-- LC19: before the half period the torus coordinate has no pole and no turning point: for 0 < t < a/2,
u t is off the standard lattice and the real derivative Re X'(t) is not zero. -/
theorem no_turning_before_half (C : WeierstrassCurve ℚ) (τ : UpperHalfPlane)
    (hCE : (C.map (algebraMap ℚ ℂ)).IsElliptic)
    (σ : (OAI.NumberTheory.Transcendence.Modularity.EC.Short τ).Iso
      (@OAI.NumberTheory.Transcendence.Modularity.EC.mk ℂ _ (C.map (algebraMap ℚ ℂ)) hCE))
    (M : PeriodPair)
    (hMs : OAI.NumberTheory.Transcendence.MixedTate.Elliptic.LatticeScale
      (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ) M (((σ.c.u : ℂˣ) : ℂ))⁻¹)
    (a : ℝ) (ha : 0 < a) (hcyc : ∀ x : ℝ, (x : ℂ) ∈ M.lattice ↔ ∃ n : ℤ, x = n * a)
    (t : ℝ) (ht : 0 < t) (hta : t < a / 2) :
    ((σ.c.u : ℂˣ) : ℂ) * (t : ℂ) ∉ (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).lattice ∧
      (((σ.c.u : ℂˣ) : ℂ) ^ 3 *
        (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).derivWeierstrassP
          (((σ.c.u : ℂˣ) : ℂ) * (t : ℂ))).re ≠ 0 := by
  have hoff : ((σ.c.u : ℂˣ) : ℂ) * (t : ℂ) ∉
      (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).lattice :=
    (off_curve_lattice C τ hCE σ M hMs (t : ℂ)).not.mpr
      (no_real_period_below M a ha hcyc t ht (by linarith))
  refine ⟨hoff, ?_⟩
  have h2t : ((2 * t : ℝ) : ℂ) ∉ M.lattice := no_real_period_below M a ha hcyc (2 * t) (by linarith) (by linarith)
  have hne : ((σ.c.u : ℂˣ) : ℂ) ^ 3 *
      (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).derivWeierstrassP
        (((σ.c.u : ℂˣ) : ℂ) * (t : ℂ)) ≠ 0 := by
    intro h0
    have h1 := (torus_turning C τ hCE σ (t : ℂ)).mp h0
    have h3 := (turning_curve_lattice C τ hCE σ M hMs (t : ℂ)).mp h1
    apply h2t
    have e : ((2 * t : ℝ) : ℂ) = 2 * (t : ℂ) := by push_cast; ring
    rw [e]; exact h3
  obtain ⟨-, him⟩ := real_branch _ _ t (torus_ode C τ hCE σ (t : ℂ) hoff).1
    (Filter.Eventually.of_forall (fun s => torus_real C τ hCE σ s))
  intro hre
  exact hne (Complex.ext (by simpa using hre) (by simpa using him))

/-- LC19: the real derivative Re X' is continuous at every real t with u t off the lattice. -/
theorem deriv_re_continuousAt (C : WeierstrassCurve ℚ) (τ : UpperHalfPlane)
    (hCE : (C.map (algebraMap ℚ ℂ)).IsElliptic)
    (σ : (OAI.NumberTheory.Transcendence.Modularity.EC.Short τ).Iso
      (@OAI.NumberTheory.Transcendence.Modularity.EC.mk ℂ _ (C.map (algebraMap ℚ ℂ)) hCE))
    (t : ℝ)
    (hoff : ((σ.c.u : ℂˣ) : ℂ) * (t : ℂ) ∉
      (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).lattice) :
    ContinuousAt (fun s : ℝ => (((σ.c.u : ℂˣ) : ℂ) ^ 3 *
        (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).derivWeierstrassP
          (((σ.c.u : ℂˣ) : ℂ) * (s : ℂ))).re) t := by
  have h1 : ContinuousAt (fun z : ℂ => ((σ.c.u : ℂˣ) : ℂ) * z) (t : ℂ) :=
    (continuous_const.mul continuous_id).continuousAt
  have h2 : ContinuousAt (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).derivWeierstrassP
      (((σ.c.u : ℂˣ) : ℂ) * (t : ℂ)) :=
    (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.ana_Y hoff).continuousAt
  have h3 : ContinuousAt (fun z : ℂ => ((σ.c.u : ℂˣ) : ℂ) ^ 3 *
      (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).derivWeierstrassP
        (((σ.c.u : ℂˣ) : ℂ) * z)) (t : ℂ) := continuousAt_const.mul (h2.comp h1)
  exact Complex.continuous_re.continuousAt.comp (h3.comp Complex.continuous_ofReal.continuousAt)
