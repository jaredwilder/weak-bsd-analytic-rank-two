namespace FullBSDQ.LC

/-- LC13: the torus coordinate has a double pole with leading coefficient exactly 1 at the origin:
X(s) = 1/s² + (u² ℘₀(u s) + r), where ℘₀ is the Weierstrass function with its pole term removed. -/
theorem torus_pole (C : WeierstrassCurve ℚ) (τ : UpperHalfPlane)
    (hCE : (C.map (algebraMap ℚ ℂ)).IsElliptic)
    (σ : (OAI.NumberTheory.Transcendence.Modularity.EC.Short τ).Iso (@OAI.NumberTheory.Transcendence.Modularity.EC.mk ℂ _ (C.map (algebraMap ℚ ℂ)) hCE)) (s : ℂ) (hs : s ≠ 0) :
    ((σ.c.u : ℂˣ) : ℂ) ^ 2 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassP (((σ.c.u : ℂˣ) : ℂ) * s) + σ.c.r =
      1 / s ^ 2 + (((σ.c.u : ℂˣ) : ℂ) ^ 2 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassPExcept 0 (((σ.c.u : ℂˣ) : ℂ) * s) + σ.c.r) := by
  have hu : ((σ.c.u : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
  rw [OAI.NumberTheory.Transcendence.MixedTate.Elliptic.expand_X]
  field_simp
  ring

end FullBSDQ.LC

#print axioms FullBSDQ.LC.torus_pole
