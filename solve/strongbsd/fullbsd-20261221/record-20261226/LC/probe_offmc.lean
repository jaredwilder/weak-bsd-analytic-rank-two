namespace FullBSDQ.LC

/-- LC18: poles in the curve's own lattice: u s is a standard lattice point iff s is a period of M. -/
theorem off_curve_lattice (C : WeierstrassCurve ℚ) (τ : UpperHalfPlane)
    (hCE : (C.map (algebraMap ℚ ℂ)).IsElliptic)
    (σ : (OAI.NumberTheory.Transcendence.Modularity.EC.Short τ).Iso (@OAI.NumberTheory.Transcendence.Modularity.EC.mk ℂ _ (C.map (algebraMap ℚ ℂ)) hCE))
    (M : PeriodPair) (hMs : OAI.NumberTheory.Transcendence.MixedTate.Elliptic.LatticeScale (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ) M (((σ.c.u : ℂˣ) : ℂ))⁻¹) (s : ℂ) :
    ((σ.c.u : ℂˣ) : ℂ) * s ∈ (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).lattice ↔ s ∈ M.lattice := by
  have hu : ((σ.c.u : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
  have h := hMs.mem (((σ.c.u : ℂˣ) : ℂ) * s)
  rw [inv_mul_cancel_left₀ hu] at h
  exact h.symm

end FullBSDQ.LC

#print axioms FullBSDQ.LC.off_curve_lattice
