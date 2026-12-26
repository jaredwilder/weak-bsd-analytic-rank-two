"""Step 8 probe bodies.
 LC/probe_branch.lean  = probe_rode + probe_along theorems + branch_length:
     on a real interval where u t is off the lattice and Re X'(t) < 0, the curve's period integral between
     X(x) and X(y) equals y - x.
 LC/probe_poletop.lean = probe_pole theorem + torus_tendsto_atTop: Re X(t) -> +infinity as t -> 0+.
usage (from solve-strongbsd-20261221): python -u LC/mk_probe17.py"""
import io

EC = "OAI.NumberTheory.Transcendence.Modularity.EC"
EL = "OAI.NumberTheory.Transcendence.MixedTate.Elliptic"
U = "((σ.c.u : ℂˣ) : ℂ)"
HEAD = ("(C : WeierstrassCurve ℚ) (τ : UpperHalfPlane)\n"
        "    (hCE : (C.map (algebraMap ℚ ℂ)).IsElliptic)\n"
        "    (σ : (%s.Short τ).Iso (@%s.mk ℂ _ (C.map (algebraMap ℚ ℂ)) hCE))" % (EC, EC))


def X(v):
    return "(%s ^ 2 * (%s.stdPair τ).weierstrassP (%s * (%s : ℂ)) + σ.c.r)" % (U, EL, U, v)


def DX(v):
    return "(%s ^ 3 * (%s.stdPair τ).derivWeierstrassP (%s * (%s : ℂ)))" % (U, EL, U, v)


def RC(v):
    return "(%s ^ 2 * (%s.stdPair τ).weierstrassPExcept 0 (%s * %s) + σ.c.r)" % (U, EL, U, v)


def inner(path):
    t = io.open(path, encoding="utf-8").read()
    a = t.index("namespace FullBSDQ.LC") + len("namespace FullBSDQ.LC")
    return t[a:t.index("end FullBSDQ.LC")].strip("\n") + "\n"


branch = """
/-- LC17: the curve's period integral along its real branch. On a real interval (a, b) where u t stays off the
lattice and Re X'(t) < 0, the integral of the curve's period integrand between X(y) and X(x) equals y - x. -/
theorem branch_length %(HEAD)s (φ : ℚ →+* ℝ)
    (hint : MeasureTheory.Integrable (C.map φ).realPeriodIntegrand) (a b : ℝ)
    (hoff : ∀ t ∈ Set.Ioo a b, %(U)s * (t : ℂ) ∉ (%(EL)s.stdPair τ).lattice)
    (hneg : ∀ t ∈ Set.Ioo a b, %(DXt)s.re < 0)
    (x y : ℝ) (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b) :
    (∫ v in Set.Ioi (%(Xy)s.re), (C.map φ).realPeriodIntegrand v) -
        (∫ v in Set.Ioi (%(Xx)s.re), (C.map φ).realPeriodIntegrand v) = y - x := by
  refine tail_length (C.map φ) hint (fun t : ℝ => %(Xt)s.re) (fun t : ℝ => %(DXt)s.re) a b
    (fun t ht => ?_) x y hx hy
  obtain ⟨h1, h2⟩ := torus_real_ode C τ hCE σ φ t (hoff t ht)
  have hn := hneg t ht
  refine ⟨h1, ?_, h2, hn⟩
  rw [← h2]
  nlinarith [hn]
""" % dict(HEAD=HEAD, U=U, EL=EL, Xt=X("t"), Xx=X("x"), Xy=X("y"), DXt=DX("t"))

poletop = """
/-- LC17: the torus coordinate runs to +∞ at the pole: Re X(t) → +∞ as t → 0 from the right. -/
theorem torus_tendsto_atTop %(HEAD)s :
    Filter.Tendsto (fun t : ℝ => %(Xt)s.re) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hA : AnalyticAt ℂ ((%(EL)s.stdPair τ).weierstrassPExcept 0) 0 :=
    PeriodPair.analyticAt_weierstrassPExcept _ 0
  have hc : ContinuousAt (fun z : ℂ => %(RCz)s) 0 := by
    have h1 : ContinuousAt (fun z : ℂ => %(U)s * z) 0 := (continuous_const.mul continuous_id).continuousAt
    have h2 : ContinuousAt ((%(EL)s.stdPair τ).weierstrassPExcept 0) (%(U)s * 0) := by
      rw [mul_zero]; exact hA.continuousAt
    exact (continuousAt_const.mul (h2.comp h1)).add continuousAt_const
  have hRt : Filter.Tendsto (fun t : ℝ => %(RCt)s.re) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((fun z : ℂ => %(RCz)s) 0).re) := by
    have h := (Complex.continuous_re.continuousAt.comp hc).tendsto
    have h2 : Filter.Tendsto (fun t : ℝ => (t : ℂ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 : ℂ)) := by
      have h3 := (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using h3
    exact h.comp h2
  have hinv : Filter.Tendsto (fun t : ℝ => (t ^ 2)⁻¹) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    have h0 : Filter.Tendsto (fun t : ℝ => t ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h4 : Filter.Tendsto (fun t : ℝ => t ^ 2) (nhds 0) (nhds (0 ^ 2)) := (continuous_pow 2).tendsto 0
        simpa using h4.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact pow_pos ht 2
    first
      | exact tendsto_inv_nhdsGT_zero.comp h0
      | exact tendsto_inv_zero_atTop.comp h0
  have hsum := hinv.atTop_add hRt
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt ht)
  have e1 : (1 : ℂ) / (t : ℂ) ^ 2 = (((t ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; rw [one_div]
  rw [torus_pole C τ hCE σ (t : ℂ) ht0, e1]
  simp only [Complex.add_re, Complex.ofReal_re]
""" % dict(HEAD=HEAD, U=U, EL=EL, Xt=X("t"), RCz=RC("z"), RCt=RC("(t : ℂ)"))

out1 = ("namespace FullBSDQ.LC\n\n" + inner("LC/probe_rode.lean") + "\n" + inner("LC/probe_along.lean") + "\n" +
        branch.lstrip("\n") + "\nend FullBSDQ.LC\n\n#print axioms FullBSDQ.LC.branch_length\n")
io.open("LC/probe_branch.lean", "w", encoding="utf-8", newline="\n").write(out1)
out2 = ("namespace FullBSDQ.LC\n\n" + inner("LC/probe_pole.lean") + "\n" + poletop.lstrip("\n") +
        "\nend FullBSDQ.LC\n\n#print axioms FullBSDQ.LC.torus_tendsto_atTop\n")
io.open("LC/probe_poletop.lean", "w", encoding="utf-8", newline="\n").write(out2)
print("WROTE LC/probe_branch.lean LC/probe_poletop.lean")
