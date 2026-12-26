"""LC15b / LC15c from LC15a (step 10).
 LC15b: the count is PROVED from the part of the integral BELOW the largest root:
        exists k : Q, integral over (-inf, Re X(aR/2)] = k * (aR/2)    (LC_whole_split + the proved tail)
 LC15c: LC15b + the largest-root facts stated in the goal (LC_turning_value_is_root, LC_psi_pos_above).
usage (from solve-strongbsd-20261221): python -u LC/mk_lc15bc.py"""
import io, os, sys

a = io.open("LC15a_fullBSD_Q.lean", encoding="utf-8").read()
U = "((σ.c.u : ℂˣ) : ℂ)"
PHI = "(NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)"
CR = "(C.map %s)" % PHI
F = "%s.realPeriodIntegrand" % CR
EL = "OAI.NumberTheory.Transcendence.MixedTate.Elliptic"
INT = ("(FullBSDTower.realPeriodIntegrand_integrable %s (by rw [WeierstrassCurve.map_Δ]; "
       "exact (map_ne_zero _).mpr C.isUnit_Δ.ne_zero))") % CR
XA = "(%s ^ 2 * (%s.stdPair τ).weierstrassP (%s * ((aR / 2 : ℝ) : ℂ)) + σ.c.r).re" % (U, EL, U)
oldCount = ("have hCount : ∃ k : ℚ, (∫ (x : ℝ), %(F)s x) = (k : ℝ) * (aR / 2) := "
            "?Q2a_whole_integral_is_rational_multiple_of_the_half_period; ") % dict(F=F)
assert a.count(oldCount) == 1, a.count(oldCount)
newCount = (
    "have hRest : ∃ k : ℚ, (∫ x in Set.Iic %(XA)s, %(F)s x) = (k : ℝ) * (aR / 2) := "
    "?Q2a_integral_below_the_largest_root_is_rational_multiple_of_the_half_period; "
    "have hCount : ∃ k : ℚ, (∫ (x : ℝ), %(F)s x) = (k : ℝ) * (aR / 2) := (by "
    "obtain ⟨k, hk⟩ := hRest; refine ⟨k + 1, ?_⟩; "
    "rw [FullBSDQ.LC_whole_split %(F)s %(INT)s %(XA)s, hk, hTail]; push_cast; ring); "
) % dict(XA=XA, F=F, INT=INT)
b = a.replace(oldCount, newCount)
anchor = "have hRest : ∃ k : ℚ, "
assert b.count(anchor) == 1
insC = ("have hroot := FullBSDQ.LC_turning_value_is_root C τ hCE σ Mc hMs aR haR hcyc %(PHI)s; "
        "have hpos := FullBSDQ.LC_psi_pos_above C τ hCE σ Mc hMs aR haR hcyc %(PHI)s; ") % dict(PHI=PHI)
c = b.replace(anchor, insC + anchor)
for name, text in (("LC15b_fullBSD_Q.lean", b), ("LC15c_fullBSD_Q.lean", c)):
    if os.path.exists(name):
        sys.exit("REFUSED: %s exists" % name)
    io.open(name, "w", encoding="utf-8", newline="\n").write(text)
    print("WROTE", name, text.count("\ntheorem LC_"))
