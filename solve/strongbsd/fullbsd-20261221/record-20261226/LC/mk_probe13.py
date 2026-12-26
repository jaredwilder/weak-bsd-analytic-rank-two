"""Step 7 probe bodies (five new lemmas for the period integral), written to LC/probe_*.lean.
usage (from solve-strongbsd-20261221): python -u LC/mk_probe13.py"""
import io

EC = "OAI.NumberTheory.Transcendence.Modularity.EC"
EL = "OAI.NumberTheory.Transcendence.MixedTate.Elliptic"
U = "((σ.c.u : ℂˣ) : ℂ)"
HEAD = ("(C : WeierstrassCurve ℚ) (τ : UpperHalfPlane)\n"
        "    (hCE : (C.map (algebraMap ℚ ℂ)).IsElliptic)\n"
        "    (σ : (%s.Short τ).Iso (@%s.mk ℂ _ (C.map (algebraMap ℚ ℂ)) hCE))" % (EC, EC))

tend = """namespace FullBSDQ.LC

/-- LC13: the tail of an integrable function goes to 0: ∫ over (y, ∞) → 0 as y → ∞. For the period integrand this
is F(∞) = 0, the value of the tail integral at the pole of the torus coordinate. -/
theorem tail_tendsto_zero (f : ℝ → ℝ) (a : ℝ) (hf : MeasureTheory.IntegrableOn f (Set.Ioi a)) :
    Filter.Tendsto (fun y : ℝ => ∫ t in Set.Ioi y, f t) Filter.atTop (nhds 0) := by
  have h1 := MeasureTheory.intervalIntegral_tendsto_integral_Ioi a hf Filter.tendsto_id
  have h2 : Filter.Tendsto (fun y : ℝ => (∫ t in Set.Ioi a, f t) - ∫ t in a..y, f t) Filter.atTop
      (nhds ((∫ t in Set.Ioi a, f t) - ∫ t in Set.Ioi a, f t)) := tendsto_const_nhds.sub h1
  rw [sub_self] at h2
  refine h2.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop a] with y hy
  have h3 := intervalIntegral.integral_Ioi_sub_Ioi hf hy
  linarith

end FullBSDQ.LC

#print axioms FullBSDQ.LC.tail_tendsto_zero
"""

pole = """namespace FullBSDQ.LC

/-- LC13: the torus coordinate has a double pole with leading coefficient exactly 1 at the origin:
X(s) = 1/s² + (u² ℘₀(u s) + r), where ℘₀ is the Weierstrass function with its pole term removed. -/
theorem torus_pole %(HEAD)s (s : ℂ) (hs : s ≠ 0) :
    %(U)s ^ 2 * (%(EL)s.stdPair τ).weierstrassP (%(U)s * s) + σ.c.r =
      1 / s ^ 2 + (%(U)s ^ 2 * (%(EL)s.stdPair τ).weierstrassPExcept 0 (%(U)s * s) + σ.c.r) := by
  have hu : %(U)s ≠ 0 := Units.ne_zero _
  rw [%(EL)s.expand_X]
  field_simp
  ring

end FullBSDQ.LC

#print axioms FullBSDQ.LC.torus_pole
""" % dict(HEAD=HEAD, U=U, EL=EL)

reflect = """namespace FullBSDQ.LC

/-- LC13: reflection at a half-lattice point: if 2 u s0 is in the lattice then ℘(u (2 s0 - s)) = ℘(u s), so the
torus coordinate retraces its values after a turning point. -/
theorem torus_reflect %(HEAD)s (s0 s : ℂ)
    (h : 2 * (%(U)s * s0) ∈ (%(EL)s.stdPair τ).lattice) :
    (%(EL)s.stdPair τ).weierstrassP (%(U)s * (2 * s0 - s)) =
      (%(EL)s.stdPair τ).weierstrassP (%(U)s * s) := by
  have e : %(U)s * (2 * s0 - s) = -(%(U)s * s) + 2 * (%(U)s * s0) := by ring
  rw [e, %(EL)s.per_X h (-(%(U)s * s))]
  first
    | exact PeriodPair.weierstrassP_neg _ _
    | simp

end FullBSDQ.LC

#print axioms FullBSDQ.LC.torus_reflect
""" % dict(HEAD=HEAD, U=U, EL=EL)

split = """namespace FullBSDQ.LC

/-- LC13: the whole-line integral splits at any real e into the part up to e and the tail beyond e. -/
theorem whole_split (f : ℝ → ℝ) (hf : MeasureTheory.Integrable f) (e : ℝ) :
    (∫ x, f x) = (∫ x in Set.Iic e, f x) + ∫ x in Set.Ioi e, f x := by
  first
    | exact (MeasureTheory.integral_Iic_add_Ioi hf.integrableOn hf.integrableOn).symm
    | exact (intervalIntegral.integral_Iic_add_Ioi hf.integrableOn hf.integrableOn).symm
    | (rw [← MeasureTheory.integral_add_compl measurableSet_Iic hf, Set.compl_Iic])

end FullBSDQ.LC

#print axioms FullBSDQ.LC.whole_split
"""

realb = """namespace FullBSDQ.LC

/-- LC13: a complex-differentiable function that is real-valued on a real neighbourhood of s has a real derivative
there, and its real part is differentiable along the real line with that derivative. This carries the complex
period equation of the torus coordinate to a real one. -/
theorem real_branch (g : ℂ → ℂ) (g' : ℂ) (s : ℝ) (hg : HasDerivAt g g' (s : ℂ))
    (hreal : ∀ᶠ t : ℝ in nhds s, (g (t : ℂ)).im = 0) :
    HasDerivAt (fun t : ℝ => (g (t : ℂ)).re) g'.re s ∧ g'.im = 0 := by
  refine ⟨hg.real_of_complex, ?_⟩
  have h1 : HasDerivAt (fun t : ℝ => g (t : ℂ)) g' s := hg.comp_ofReal
  have h2 : HasDerivAt (fun t : ℝ => (g (t : ℂ)).im) g'.im s := by
    have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s h1
    exact h
  have h3 : HasDerivAt (fun t : ℝ => (g (t : ℂ)).im) 0 s :=
    (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hreal
  exact h2.unique h3

end FullBSDQ.LC

#print axioms FullBSDQ.LC.real_branch
"""

for name, text in (("tend", tend), ("pole", pole), ("reflect", reflect), ("split", split), ("realb", realb)):
    io.open("LC/probe_%s.lean" % name, "w", encoding="utf-8", newline="\n").write(text)
    print("WROTE LC/probe_%s.lean" % name)
