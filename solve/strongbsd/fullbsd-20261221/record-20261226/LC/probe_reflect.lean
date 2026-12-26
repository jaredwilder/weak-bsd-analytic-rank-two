namespace FullBSDQ.LC

/-- LC13: reflection at a half-lattice point: if 2 u s0 is in the lattice then ℘(u (2 s0 - s)) = ℘(u s), so the
torus coordinate retraces its values after a turning point. -/
theorem torus_reflect (C : WeierstrassCurve ℚ) (τ : UpperHalfPlane)
    (hCE : (C.map (algebraMap ℚ ℂ)).IsElliptic)
    (σ : (OAI.NumberTheory.Transcendence.Modularity.EC.Short τ).Iso (@OAI.NumberTheory.Transcendence.Modularity.EC.mk ℂ _ (C.map (algebraMap ℚ ℂ)) hCE)) (s0 s : ℂ)
    (h : 2 * (((σ.c.u : ℂˣ) : ℂ) * s0) ∈ (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).lattice) :
    (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassP (((σ.c.u : ℂˣ) : ℂ) * (2 * s0 - s)) =
      (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassP (((σ.c.u : ℂˣ) : ℂ) * s) := by
  have e : ((σ.c.u : ℂˣ) : ℂ) * (2 * s0 - s) = -(((σ.c.u : ℂˣ) : ℂ) * s) + 2 * (((σ.c.u : ℂˣ) : ℂ) * s0) := by ring
  rw [e, OAI.NumberTheory.Transcendence.MixedTate.Elliptic.per_X h (-(((σ.c.u : ℂˣ) : ℂ) * s))]
  first
    | exact PeriodPair.weierstrassP_neg _ _
    | simp

end FullBSDQ.LC

#print axioms FullBSDQ.LC.torus_reflect
