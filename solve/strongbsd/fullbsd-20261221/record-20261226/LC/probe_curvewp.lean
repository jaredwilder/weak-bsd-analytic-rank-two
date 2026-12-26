namespace FullBSDQ.LC

/-- LC18: the torus coordinate is the Weierstrass function of the curve's OWN lattice plus the rational shift:
u² ℘_τ(u z) = ℘_M(z) for the curve's period pair M. -/
theorem torus_eq_curve_wp (C : WeierstrassCurve ℚ) (τ : UpperHalfPlane)
    (hCE : (C.map (algebraMap ℚ ℂ)).IsElliptic)
    (σ : (OAI.NumberTheory.Transcendence.Modularity.EC.Short τ).Iso (@OAI.NumberTheory.Transcendence.Modularity.EC.mk ℂ _ (C.map (algebraMap ℚ ℂ)) hCE))
    (M : PeriodPair) (hMs : OAI.NumberTheory.Transcendence.MixedTate.Elliptic.LatticeScale (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ) M (((σ.c.u : ℂˣ) : ℂ))⁻¹) (z : ℂ) :
    ((σ.c.u : ℂˣ) : ℂ) ^ 2 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassP (((σ.c.u : ℂˣ) : ℂ) * z) = M.weierstrassP z := by
  have hu : ((σ.c.u : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
  have hX := hMs.X (((σ.c.u : ℂˣ) : ℂ) * z)
  rw [inv_mul_cancel_left₀ hu] at hX
  rw [hX]; field_simp

end FullBSDQ.LC

#print axioms FullBSDQ.LC.torus_eq_curve_wp
