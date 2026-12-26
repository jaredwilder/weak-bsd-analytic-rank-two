"""Build two probe bodies from earlier clean ones plus one new theorem each (step 5 avenues 4 and 5).
 LC/probe_pair.lean  = probe_real.lean's theorems + curve_pair (the curve's own period pair, rational invariants)
 LC/probe_tail2.lean = probe_tail.lean's theorem + integrand_tail_deriv (F' = -integrand, unconditional on Psi > 0)
usage (from solve-strongbsd-20261221): python LC/mk_probe11.py"""
import io

EC = "OAI.NumberTheory.Transcendence.Modularity.EC"
EL = "OAI.NumberTheory.Transcendence.MixedTate.Elliptic"
U = "((σ.c.u : ℂˣ) : ℂ)"
pair = """
/-- LC11: the curve's OWN period pair exists: the standard pair scaled by u⁻¹, and its invariants g₂, g₃ are the
rational numbers -2 b₄ + b₂²/12 and -b₆ + b₂ b₄/6 - b₂³/216 of the curve over ℚ. -/
theorem curve_pair (C : WeierstrassCurve ℚ) (τ : UpperHalfPlane)
    (hCE : (C.map (algebraMap ℚ ℂ)).IsElliptic)
    (σ : (%(EC)s.Short τ).Iso (@%(EC)s.mk ℂ _ (C.map (algebraMap ℚ ℂ)) hCE)) :
    ∃ M : PeriodPair, %(EL)s.LatticeScale (%(EL)s.stdPair τ) M (%(U)s)⁻¹ ∧
      M.g₂ = ((-2 * C.b₄ + C.b₂ ^ 2 / 12 : ℚ) : ℂ) ∧
      M.g₃ = ((-C.b₆ + C.b₂ * C.b₄ / 6 - C.b₂ ^ 3 / 216 : ℚ) : ℂ) := by
  obtain ⟨-, hg2, hg3⟩ := torus_rational C τ hCE σ
  have hu : (%(U)s)⁻¹ ≠ 0 := inv_ne_zero (Units.ne_zero _)
  have hs := %(EL)s.scalePair_scale (%(EL)s.stdPair τ) (%(U)s)⁻¹ hu
  refine ⟨_, hs, ?_, ?_⟩
  · rw [hs.g₂, inv_pow, div_inv_eq_mul, mul_comm]
    exact hg2
  · rw [hs.g₃, inv_pow, div_inv_eq_mul, mul_comm]
    exact hg3
""" % dict(EC=EC, EL=EL, U=U)

tail2 = """
/-- LC11: for the curve's own period integrand the tail integral F(y) = ∫ over (y, ∞) is differentiable at every x
where the 2-torsion cubic is positive, with F'(x) = -1/√Ψ₂Sq(x). -/
theorem integrand_tail_deriv (W : WeierstrassCurve ℝ) (hint : MeasureTheory.Integrable W.realPeriodIntegrand)
    (x : ℝ) (hx : 0 < W.Ψ₂Sq.eval x) :
    HasDerivAt (fun y : ℝ => ∫ t in Set.Ioi y, W.realPeriodIntegrand t) (-(W.realPeriodIntegrand x)) x := by
  have hc : ContinuousAt W.realPeriodIntegrand x := by
    unfold WeierstrassCurve.realPeriodIntegrand
    exact ContinuousAt.inv₀ ((Real.continuous_sqrt.continuousAt).comp (W.Ψ₂Sq.continuous.continuousAt))
      (Real.sqrt_ne_zero'.mpr hx)
  have hmeas : Measurable W.realPeriodIntegrand := by
    unfold WeierstrassCurve.realPeriodIntegrand
    exact (Real.continuous_sqrt.measurable.comp W.Ψ₂Sq.continuous.measurable).inv
  exact tail_deriv _ (x - 1) x hint.integrableOn (by linarith) hc
    hmeas.stronglyMeasurable.stronglyMeasurableAtFilter
"""


def add(src, new, dst, axiom_name):
    t = io.open(src, encoding="utf-8").read()
    i = t.index("end FullBSDQ.LC")
    out = t[:i] + new.lstrip("\n") + "\n" + "end FullBSDQ.LC\n\n#print axioms FullBSDQ.LC.%s\n" % axiom_name
    io.open(dst, "w", encoding="utf-8", newline="\n").write(out)
    print("WROTE", dst)


add("LC/probe_real.lean", pair, "LC/probe_pair.lean", "curve_pair")
add("LC/probe_tail.lean", tail2, "LC/probe_tail2.lean", "integrand_tail_deriv")
