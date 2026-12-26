"""LC15a (next head): the tail part of the period statement is PROVED in the whole proof.
Base LC14c (cyclic real periods in the goal).  Installs the whole clean bundle, then proves
Q2a_tail_from_the_torus_value_at_the_half_period from LC_tail_half_period with s0 = aR/2, leaving only the count:
  exists k : Q, whole integral = k * (aR / 2).
usage (from solve-strongbsd-20261221): python -u LC/mk_lc15.py [OUT_STEM]"""
import io, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lc_install, mk_bundle

out_stem = sys.argv[1] if len(sys.argv) > 1 else "LC15a"
base = io.open("LC14c_fullBSD_Q.lean", encoding="utf-8").read()
names, text = mk_bundle.bundle()
body = "namespace FullBSDQ.LC\n\n" + text + "\nend FullBSDQ.LC\n"
base, installed = lc_install.install(base, body)

U = "((σ.c.u : ℂˣ) : ℂ)"
PHI = "(NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)"
CR = "(C.map %s)" % PHI
F = "%s.realPeriodIntegrand" % CR
EL = "OAI.NumberTheory.Transcendence.MixedTate.Elliptic"
INT = ("(FullBSDTower.realPeriodIntegrand_integrable %s (by rw [WeierstrassCurve.map_Δ]; "
       "exact (map_ne_zero _).mpr C.isUnit_Δ.ne_zero))") % CR
XS0 = "(%s ^ 2 * (%s.stdPair τ).weierstrassP (%s * (s0 : ℂ)) + σ.c.r).re" % (U, EL, U)
XA = "(%s ^ 2 * (%s.stdPair τ).weierstrassP (%s * ((aR / 2 : ℝ) : ℂ)) + σ.c.r).re" % (U, EL, U)
B5TYPE = ("∃ s0 : ℝ, 0 < s0 ∧ ((2 * s0 : ℝ) : ℂ) ∈ Mc.lattice ∧ "
          "(∫ x in Set.Ioi %(XS0)s, %(F)s x) = s0 ∧ "
          "∃ k : ℚ, (∫ (x : ℝ), %(F)s x) = (k : ℝ) * ∫ x in Set.Ioi %(XS0)s, %(F)s x") % dict(XS0=XS0, F=F)
oldB5 = "have hB5 : %s := ?Q2a_tail_from_the_torus_value_at_the_half_period; " % B5TYPE
assert base.count(oldB5) == 1, base.count(oldB5)
newB5 = (
    "have hTail : (∫ x in Set.Ioi %(XA)s, %(F)s x) = aR / 2 := "
    "FullBSDQ.LC_tail_half_period C τ hCE σ Mc hMs aR haR hcyc %(PHI)s %(INT)s; "
    "have hCount : ∃ k : ℚ, (∫ (x : ℝ), %(F)s x) = (k : ℝ) * (aR / 2) := "
    "?Q2a_whole_integral_is_rational_multiple_of_the_half_period; "
    "have hB5 : %(B5TYPE)s := (by "
    "obtain ⟨k, hk⟩ := hCount; "
    "have e : ((2 * (aR / 2) : ℝ) : ℂ) = (aR : ℂ) := (by push_cast; ring); "
    "exact ⟨aR / 2, by linarith, (by rw [e]; exact (hcyc aR).mpr ⟨1, by simp⟩), hTail, k, "
    "(by rw [hTail]; exact hk)⟩); "
) % dict(XA=XA, F=F, PHI=PHI, INT=INT, B5TYPE=B5TYPE)
out = base.replace(oldB5, newB5)
name = out_stem + "_fullBSD_Q.lean"
if os.path.exists(name):
    sys.exit("REFUSED: %s exists" % name)
io.open(name, "w", encoding="utf-8", newline="\n").write(out)
print("WROTE %s  helpers=%d  newly installed=%d" % (name, out.count("\ntheorem LC_"), len(installed)))
