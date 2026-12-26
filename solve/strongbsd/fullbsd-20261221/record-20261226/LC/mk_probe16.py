"""LC/probe_rode.lean = probe_ode + probe_treal + probe_realb theorems + torus_real_ode:
the REAL period equation. For real s with u s off the lattice, Xr(t) = Re X(t) is differentiable at s with
derivative d = Re X'(s), and d^2 = Psi2Sq of the curve over R at Xr(s).
usage (from solve-strongbsd-20261221): python -u LC/mk_probe16.py"""
import io

EC = "OAI.NumberTheory.Transcendence.Modularity.EC"
EL = "OAI.NumberTheory.Transcendence.MixedTate.Elliptic"
U = "((σ.c.u : ℂˣ) : ℂ)"
X = "(%(U)s ^ 2 * (%(EL)s.stdPair τ).weierstrassP (%(U)s * (%%s : ℂ)) + σ.c.r)" % dict(U=U, EL=EL)
DX = "(%(U)s ^ 3 * (%(EL)s.stdPair τ).derivWeierstrassP (%(U)s * (%%s : ℂ)))" % dict(U=U, EL=EL)


def inner(path):
    t = io.open(path, encoding="utf-8").read()
    a = t.index("namespace FullBSDQ.LC") + len("namespace FullBSDQ.LC")
    return t[a:t.index("end FullBSDQ.LC")].strip("\n") + "\n"


new = """
/-- LC16: the 2-torsion cubic of the curve over ℂ, evaluated at a real point, is the cubic of the curve over ℝ. -/
theorem psi_real_complex (C : WeierstrassCurve ℚ) (φ : ℚ →+* ℝ) (x : ℝ) :
    Polynomial.eval (x : ℂ) (C.map (algebraMap ℚ ℂ)).Ψ₂Sq =
      ((Polynomial.eval x (C.map φ).Ψ₂Sq : ℝ) : ℂ) := by
  simp only [WeierstrassCurve.Ψ₂Sq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄,
    WeierstrassCurve.map_b₆, eq_ratCast]
  push_cast
  ring

/-- LC16: the REAL period equation. For real s with u s off the lattice, Xr(t) = Re X(t) is differentiable at s
with derivative d = Re X'(s), and d² = Ψ₂Sq of the curve over ℝ at Xr(s). -/
theorem torus_real_ode (C : WeierstrassCurve ℚ) (τ : UpperHalfPlane)
    (hCE : (C.map (algebraMap ℚ ℂ)).IsElliptic)
    (σ : (%(EC)s.Short τ).Iso (@%(EC)s.mk ℂ _ (C.map (algebraMap ℚ ℂ)) hCE)) (φ : ℚ →+* ℝ) (s : ℝ)
    (hs : %(U)s * (s : ℂ) ∉ (%(EL)s.stdPair τ).lattice) :
    HasDerivAt (fun t : ℝ => %(Xt)s.re) %(DXs)s.re s ∧
      %(DXs)s.re ^ 2 = Polynomial.eval (%(Xs)s.re) (C.map φ).Ψ₂Sq := by
  obtain ⟨hd, hsq⟩ := torus_ode C τ hCE σ (s : ℂ) hs
  obtain ⟨h1, h2⟩ := real_branch _ _ s hd (Filter.Eventually.of_forall (fun t => torus_real C τ hCE σ t))
  refine ⟨h1, ?_⟩
  have hXre : %(Xs)s = ((%(Xs)s.re : ℝ) : ℂ) :=
    Complex.ext (by simp) (by rw [torus_real C τ hCE σ s]; simp)
  have hdre : %(DXs)s = ((%(DXs)s.re : ℝ) : ℂ) :=
    Complex.ext (by simp) (by rw [h2]; simp)
  rw [hXre, psi_real_complex C φ, hdre] at hsq
  exact_mod_cast hsq
""" % dict(EC=EC, EL=EL, U=U, Xt=X % "t", Xs=X % "s", DXs=DX % "s")

out = ("namespace FullBSDQ.LC\n\n" + inner("LC/probe_ode.lean") + "\n" + inner("LC/probe_treal.lean") + "\n" +
       inner("LC/probe_realb.lean") + "\n" + new.lstrip("\n") +
       "\nend FullBSDQ.LC\n\n#print axioms FullBSDQ.LC.torus_real_ode\n")
io.open("LC/probe_rode.lean", "w", encoding="utf-8", newline="\n").write(out)
print("WROTE LC/probe_rode.lean")
