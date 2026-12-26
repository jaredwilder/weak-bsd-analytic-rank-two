"""LC12a..LC12h (step 7, /jspace): eight routes on the head LC11c, whole proof of fullBSD_Q each.
 a  real anchor restated in the CURVE'S OWN lattice Mc (no u, no tau): Re symbol gamma1 = q * w, w a period of Mc
 b  period statement restated in Mc: twice the tail integral is a period of Mc
 c  helper LC_tail_tendsto_zero: the tail integral goes to 0 at +infinity (its value at the pole)
 d  helper LC_torus_pole: X(s) = 1/s^2 + regular part
 e  helper LC_real_branch: real-valued on a real neighbourhood => real derivative, real part differentiable
 f  helper LC_torus_reflect: wp(u(2 s0 - s)) = wp(u s) at a half-lattice point
 g  helper LC_whole_split: whole integral = part up to e + tail; the count statement asks only about the part up to e
 h  both statements in Mc at once: rank-0 rationality from two statements about the curve's own lattice
usage (from solve-strongbsd-20261221): python -u LC/mk_lc12.py"""
import io, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lc_install

base = io.open("LC11c_fullBSD_Q.lean", encoding="utf-8").read()
U = "((σ.c.u : ℂˣ) : ℂ)"
CR = "(C.map (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace))"
F = "%s.realPeriodIntegrand" % CR
EL = "OAI.NumberTheory.Transcendence.MixedTate.Elliptic"
LAT = "(%s.stdPair τ).lattice" % EL
RHS = "(m : ℂ) * (τ : ℂ) + (n : ℂ)"
SYM = "OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol"
G1 = "(((%s γ1 f).re : ℝ) : ℂ)" % SYM
INT = ("(FullBSDTower.realPeriodIntegrand_integrable %s (by rw [WeierstrassCurve.map_Δ]; "
       "exact (map_ne_zero _).mpr C.isUnit_Δ.ne_zero))") % CR
TAIL = "(∫ x in Set.Ioi e, %s x)" % F

oldB2 = ("have hB2 : ∃ (e s0 : ℝ) (k : ℚ), 2 * (%(U)s * (s0 : ℂ)) ∈ %(LAT)s ∧ "
         "(∫ x in Set.Ioi e, %(F)s x) = s0 ∧ (∫ (x : ℝ), %(F)s x) = (k : ℝ) * ∫ x in Set.Ioi e, %(F)s x := "
         "?Q2a_tail_is_half_period_and_whole_is_rational_multiple_of_tail; ") % dict(U=U, LAT=LAT, F=F)
oldC1 = "have hC1 : ∃ m n : ℚ, %s * %s = %s := ?Q2a_gamma0_loop_period_in_curve_lattice; " % (U, G1, RHS)
assert base.count(oldB2) == 1 and base.count(oldC1) == 1, (base.count(oldB2), base.count(oldC1))
B2TYPE = oldB2[len("have hB2 : "):oldB2.index(" := ?Q2a_tail")]

getM = "obtain ⟨Mc, hMs, hMg2, hMg3⟩ := FullBSDQ.LC_curve_pair C τ hCE σ; "
HU = "have hu : %s ≠ 0 := Units.ne_zero _; " % U
newC1 = (
    "have hC0 : ∃ w ∈ Mc.lattice, ∃ q : ℚ, %(G1)s = (q : ℂ) * w := "
    "?Q2a_real_anchor_is_rational_multiple_of_a_curve_period; "
    "have hC1 : ∃ m n : ℚ, %(U)s * %(G1)s = %(RHS)s := (by "
    "obtain ⟨w, hw, q, hq⟩ := hC0; " + HU +
    "have hw' : %(U)s * w ∈ %(LAT)s := (hMs.mem (%(U)s * w)).mp (by rwa [inv_mul_cancel_left₀ hu]); "
    "obtain ⟨a, b, hab⟩ := %(EL)s.mem_lat.mp hw'; "
    "refine ⟨q * a, q * b, ?_⟩; rw [hq]; push_cast; linear_combination (-(q : ℂ)) * hab); "
) % dict(G1=G1, U=U, RHS=RHS, LAT=LAT, EL=EL)
newB2 = (
    "have hB3 : ∃ (e s0 : ℝ) (k : ℚ), ((2 * s0 : ℝ) : ℂ) ∈ Mc.lattice ∧ "
    "(∫ x in Set.Ioi e, %(F)s x) = s0 ∧ (∫ (x : ℝ), %(F)s x) = (k : ℝ) * ∫ x in Set.Ioi e, %(F)s x := "
    "?Q2a_twice_the_tail_integral_is_a_curve_period; "
    "have hB2 : %(B2TYPE)s := (by "
    "obtain ⟨e, s0, k, hmem, h1, h2⟩ := hB3; " + HU +
    "have h' : %(U)s * ((2 * s0 : ℝ) : ℂ) ∈ %(LAT)s := "
    "(hMs.mem (%(U)s * ((2 * s0 : ℝ) : ℂ))).mp (by rwa [inv_mul_cancel_left₀ hu]); "
    "have e2 : 2 * (%(U)s * (s0 : ℂ)) = %(U)s * ((2 * s0 : ℝ) : ℂ) := (by push_cast; ring); "
    "refine ⟨e, s0, k, ?_, h1, h2⟩; rw [e2]; exact h'); "
) % dict(F=F, U=U, LAT=LAT, B2TYPE=B2TYPE)
newB2g = (
    "have hB4 : ∃ (e s0 : ℝ) (k : ℚ), 2 * (%(U)s * (s0 : ℂ)) ∈ %(LAT)s ∧ "
    "(∫ x in Set.Ioi e, %(F)s x) = s0 ∧ (∫ x in Set.Iic e, %(F)s x) = (k : ℝ) * ∫ x in Set.Ioi e, %(F)s x := "
    "?Q2a_tail_is_half_period_and_rest_is_rational_multiple_of_tail; "
    "have hB2 : %(B2TYPE)s := (by "
    "obtain ⟨e, s0, k, hmem, h1, h2⟩ := hB4; "
    "refine ⟨e, s0, k + 1, hmem, h1, ?_⟩; "
    "rw [FullBSDQ.LC_whole_split _ %(INT)s e, h2]; push_cast; ring); "
) % dict(F=F, U=U, LAT=LAT, B2TYPE=B2TYPE, INT=INT)


def body(name):
    return io.open("LC/probe_%s.lean" % name, encoding="utf-8").read()


def inst(text, *names):
    for n in names:
        text, _ = lc_install.install(text, body(n))
    return text


def before_B(text, ins):
    assert text.count(oldB2) == 1
    return text.replace(oldB2, ins + oldB2)


outs = {}
outs["LC12a"] = inst(base, "pair").replace(oldC1, getM + newC1)
outs["LC12b"] = inst(base, "pair").replace(oldB2, getM + newB2)
outs["LC12c"] = before_B(inst(base, "tend"),
                         "have hF0 := FullBSDQ.LC_tail_tendsto_zero %s 0 %s.integrableOn; " % (F, INT))
outs["LC12d"] = before_B(inst(base, "pole"), "have hpole := FullBSDQ.LC_torus_pole C τ hCE σ; ")
outs["LC12e"] = before_B(inst(base, "realb"),
                         "have hrb := fun (s : ℝ) (hs : %s * (s : ℂ) ∉ %s) => "
                         "FullBSDQ.LC_real_branch _ _ s (hode (s : ℂ) hs).1; " % (U, LAT))
outs["LC12f"] = before_B(inst(base, "reflect"), "have hrefl := FullBSDQ.LC_torus_reflect C τ hCE σ; ")
outs["LC12g"] = inst(base, "split").replace(oldB2, newB2g)
outs["LC12h"] = inst(base, "pair").replace(oldB2, getM + newB2).replace(oldC1, newC1)

for k in outs:
    if os.path.exists(k + "_fullBSD_Q.lean"):
        sys.exit("REFUSED: %s exists" % k)
for k, text in outs.items():
    io.open(k + "_fullBSD_Q.lean", "w", encoding="utf-8", newline="\n").write(text)
    print("WROTE", k + "_fullBSD_Q.lean")
