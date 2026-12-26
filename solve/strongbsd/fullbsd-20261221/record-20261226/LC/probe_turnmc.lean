namespace FullBSDQ.LC

/-- LC18: turning points in the curve's own lattice: 2 u s is a standard lattice point iff 2 s is a period of M. -/
theorem turning_curve_lattice (C : WeierstrassCurve ℚ) (τ : UpperHalfPlane)
    (hCE : (C.map (algebraMap ℚ ℂ)).IsElliptic)
    (σ : (OAI.NumberTheory.Transcendence.Modularity.EC.Short τ).Iso (@OAI.NumberTheory.Transcendence.Modularity.EC.mk ℂ _ (C.map (algebraMap ℚ ℂ)) hCE))
    (M : PeriodPair) (hMs : OAI.NumberTheory.Transcendence.MixedTate.Elliptic.LatticeScale (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ) M (((σ.c.u : ℂˣ) : ℂ))⁻¹) (s : ℂ) :
    2 * (((σ.c.u : ℂˣ) : ℂ) * s) ∈ (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).lattice ↔ 2 * s ∈ M.lattice := by
  have hu : ((σ.c.u : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
  have h := hMs.mem (2 * (((σ.c.u : ℂˣ) : ℂ) * s))
  have e : (((σ.c.u : ℂˣ) : ℂ))⁻¹ * (2 * (((σ.c.u : ℂˣ) : ℂ) * s)) = 2 * s := by field_simp
  rw [e] at h
  exact h.symm

end FullBSDQ.LC

#print axioms FullBSDQ.LC.turning_curve_lattice
