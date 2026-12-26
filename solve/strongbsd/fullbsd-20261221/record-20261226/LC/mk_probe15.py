"""LC/probe_treal.lean = probe_pair.lean's theorems + probe_conj2.lean's theorems + torus_real:
the torus coordinate X(s) = u^2 wp(u s) + r is REAL for every real s (curve's lattice has rational invariants,
so it equals its conjugate, so its Weierstrass function is real on the reals; r is rational).
usage (from solve-strongbsd-20261221): python -u LC/mk_probe15.py"""
import io

EC = "OAI.NumberTheory.Transcendence.Modularity.EC"
EL = "OAI.NumberTheory.Transcendence.MixedTate.Elliptic"
U = "((σ.c.u : ℂˣ) : ℂ)"


def inner(path):
    t = io.open(path, encoding="utf-8").read()
    a = t.index("namespace FullBSDQ.LC") + len("namespace FullBSDQ.LC")
    return t[a:t.index("end FullBSDQ.LC")].strip("\n") + "\n"


new = """
/-- LC15: the torus coordinate of the curve is real on the real line: for every real s,
X(s) = u² ℘(u s) + r has imaginary part 0. -/
theorem torus_real (C : WeierstrassCurve ℚ) (τ : UpperHalfPlane)
    (hCE : (C.map (algebraMap ℚ ℂ)).IsElliptic)
    (σ : (%(EC)s.Short τ).Iso (@%(EC)s.mk ℂ _ (C.map (algebraMap ℚ ℂ)) hCE)) (s : ℝ) :
    (%(U)s ^ 2 * (%(EL)s.stdPair τ).weierstrassP (%(U)s * (s : ℂ)) + σ.c.r).im = 0 := by
  obtain ⟨M, hMs, hg2, hg3⟩ := curve_pair C τ hCE σ
  obtain ⟨hr, -, -⟩ := torus_rational C τ hCE σ
  have hu : %(U)s ≠ 0 := Units.ne_zero _
  have hconj := lattice_conj_of_real M (by rw [hg2]; exact map_ratCast (starRingEnd ℂ) _)
    (by rw [hg3]; exact map_ratCast (starRingEnd ℂ) _)
  have hX := hMs.X (%(U)s * (s : ℂ))
  rw [inv_mul_cancel_left₀ hu] at hX
  have e : %(U)s ^ 2 * (%(EL)s.stdPair τ).weierstrassP (%(U)s * (s : ℂ)) = M.weierstrassP (s : ℂ) := by
    rw [hX]; field_simp
  rw [e, hr, Complex.add_im, wp_real_on_reals M hconj s, Complex.ratCast_im, add_zero]
""" % dict(EC=EC, EL=EL, U=U)

out = ("namespace FullBSDQ.LC\n\n" + inner("LC/probe_pair.lean") + "\n" + inner("LC/probe_conj2.lean") + "\n" +
       new.lstrip("\n") + "\nend FullBSDQ.LC\n\n#print axioms FullBSDQ.LC.torus_real\n")
io.open("LC/probe_treal.lean", "w", encoding="utf-8", newline="\n").write(out)
print("WROTE LC/probe_treal.lean")
