"""LC13a / LC13b / LC13c (step 8) on the head LC12h (both statements in the curve's own lattice Mc).
 LC13a: installs the real-structure chain (conjugate lattice, wp real on reals, LC_torus_real, LC_torus_real_ode)
        and sharpens the period statement: the lower end e is the torus value at the half period,
        e = Re X(s0), with s0 > 0 and 2 s0 a period of Mc.
 LC13b: LC13a + LC_branch_length (the curve's period integral between X(x) and X(y) on a real decreasing branch
        equals y - x), stated in the goal for the curve.
 LC13c: LC13a + LC_torus_tendsto_atTop (Re X(t) -> +infinity as t -> 0+), stated in the goal.
usage (from solve-strongbsd-20261221): python -u LC/mk_lc13.py"""
import io, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lc_install

base = io.open("LC12h_fullBSD_Q.lean", encoding="utf-8").read()
U = "((σ.c.u : ℂˣ) : ℂ)"
PHI = "(NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)"
CR = "(C.map %s)" % PHI
F = "%s.realPeriodIntegrand" % CR
EL = "OAI.NumberTheory.Transcendence.MixedTate.Elliptic"
INT = ("(FullBSDTower.realPeriodIntegrand_integrable %s (by rw [WeierstrassCurve.map_Δ]; "
       "exact (map_ne_zero _).mpr C.isUnit_Δ.ne_zero))") % CR
XS0 = "(%s ^ 2 * (%s.stdPair τ).weierstrassP (%s * (s0 : ℂ)) + σ.c.r).re" % (U, EL, U)

oldB3 = ("have hB3 : ∃ (e s0 : ℝ) (k : ℚ), ((2 * s0 : ℝ) : ℂ) ∈ Mc.lattice ∧ "
         "(∫ x in Set.Ioi e, %(F)s x) = s0 ∧ (∫ (x : ℝ), %(F)s x) = (k : ℝ) * ∫ x in Set.Ioi e, %(F)s x := "
         "?Q2a_twice_the_tail_integral_is_a_curve_period; ") % dict(F=F)
assert base.count(oldB3) == 1, base.count(oldB3)
B3TYPE = oldB3[len("have hB3 : "):oldB3.index(" := ?Q2a_twice")]
newB3 = (
    "have hB5 : ∃ s0 : ℝ, 0 < s0 ∧ ((2 * s0 : ℝ) : ℂ) ∈ Mc.lattice ∧ "
    "(∫ x in Set.Ioi %(XS0)s, %(F)s x) = s0 ∧ "
    "∃ k : ℚ, (∫ (x : ℝ), %(F)s x) = (k : ℝ) * ∫ x in Set.Ioi %(XS0)s, %(F)s x := "
    "?Q2a_tail_from_the_torus_value_at_the_half_period; "
    "have hB3 : %(B3TYPE)s := (by "
    "obtain ⟨s0, -, hm, h1, k, h2⟩ := hB5; exact ⟨_, s0, k, hm, h1, h2⟩); "
) % dict(F=F, XS0=XS0, B3TYPE=B3TYPE)
anchor = "have hB5 : ∃ s0 : ℝ, 0 < s0 ∧ "


def body(name):
    return io.open("LC/probe_%s.lean" % name, encoding="utf-8").read()


def inst(text, *names):
    for n in names:
        text, _ = lc_install.install(text, body(n))
    return text


a0 = base.replace(oldB3, newB3)
assert a0.count(anchor) == 1
insA = ("have hXreal := FullBSDQ.LC_torus_real C τ hCE σ; "
        "have hrode := FullBSDQ.LC_torus_real_ode C τ hCE σ %s; " % PHI)
a_text = inst(a0, "rode").replace(anchor, insA + anchor)
insB = "have hbranch := FullBSDQ.LC_branch_length C τ hCE σ %s %s; " % (PHI, INT)
b_text = inst(a0, "rode", "branch").replace(anchor, insA + insB + anchor)
insC = "have hpoleTop := FullBSDQ.LC_torus_tendsto_atTop C τ hCE σ; "
c_text = inst(a0, "rode", "poletop").replace(anchor, insA + insC + anchor)

outs = {"LC13a_fullBSD_Q.lean": a_text, "LC13b_fullBSD_Q.lean": b_text, "LC13c_fullBSD_Q.lean": c_text}
for name in outs:
    if os.path.exists(name):
        sys.exit("REFUSED: %s exists" % name)
for name, text in outs.items():
    io.open(name, "w", encoding="utf-8", newline="\n").write(text)
    print("WROTE", name, text.count("\ntheorem LC_"))
