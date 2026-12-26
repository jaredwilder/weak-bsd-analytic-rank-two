"""LC14a..LC14h (step 9, /jspace) on the merged head LC13b + LC_torus_tendsto_atTop.
 a  the anchor in the curve's lattice is PROVED from: Re symbol gamma1 = q * (2 * period integral), using the period
    statement (2 s0 is a period of Mc and the integral is k * s0)
 b  + LC_real_period_exists, with Mc shown equal to its own conjugate in the goal
 c  + LC_real_periods_cyclic: the real periods of Mc are the integer multiples of one positive real
 d  + LC_tail_continuous
 e  + LC_torus_eq_curve_wp: X(z) = wp_Mc(z) + r
 f  + LC_turning_curve_lattice: turning points are the s with 2 s a period of Mc
 g  + LC_off_curve_lattice: poles are the periods of Mc
 h  + LC_sign_const_on_Ioo
usage (from solve-strongbsd-20261221): python -u LC/mk_lc14.py"""
import io, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lc_install


def body(name):
    return io.open("LC/probe_%s.lean" % name, encoding="utf-8").read()


def inst(text, *names):
    for n in names:
        text, _ = lc_install.install(text, body(n))
    return text


CR = "(C.map (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace))"
F = "%s.realPeriodIntegrand" % CR
SYM = "OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol"
G1 = "(((%s γ1 f).re : ℝ) : ℂ)" % SYM
INT = ("(FullBSDTower.realPeriodIntegrand_integrable %s (by rw [WeierstrassCurve.map_Δ]; "
       "exact (map_ne_zero _).mpr C.isUnit_Δ.ne_zero))") % CR

base = inst(io.open("LC13b_fullBSD_Q.lean", encoding="utf-8").read(), "poletop")
getM = "obtain ⟨Mc, hMs, hMg2, hMg3⟩ := FullBSDQ.LC_curve_pair C τ hCE σ; "
oldC0 = ("have hC0 : ∃ w ∈ Mc.lattice, ∃ q : ℚ, %s = (q : ℂ) * w := "
         "?Q2a_real_anchor_is_rational_multiple_of_a_curve_period; ") % G1
assert base.count(getM) == 1 and base.count(oldC0) == 1, (base.count(getM), base.count(oldC0))
newC0 = (
    "have hA : ∃ q : ℚ, (%(SYM)s γ1 f).re = (q : ℝ) * (2 * ∫ (x : ℝ), %(F)s x) := "
    "?Q2a_real_symbol_is_rational_multiple_of_the_period_integral; "
    "have hC0 : ∃ w ∈ Mc.lattice, ∃ q : ℚ, %(G1)s = (q : ℂ) * w := (by "
    "obtain ⟨q, hq⟩ := hA; obtain ⟨s0, -, hm, h1, k, h2⟩ := hB5; "
    "refine ⟨((2 * s0 : ℝ) : ℂ), hm, q * k, ?_⟩; rw [hq, h2, h1]; push_cast; ring); "
) % dict(SYM=SYM, F=F, G1=G1)
a_text = base.replace(oldC0, newC0)
CONJ = ("have hMconj := FullBSDQ.LC_lattice_conj_of_real Mc "
        "(by rw [hMg2]; exact map_ratCast (starRingEnd ℂ) _) (by rw [hMg3]; exact map_ratCast (starRingEnd ℂ) _); ")


def after_M(text, ins):
    assert text.count(getM) == 1
    return text.replace(getM, getM + ins)


outs = {
    "LC14a": a_text,
    "LC14b": after_M(inst(a_text, "rper"), CONJ + "have hrp := FullBSDQ.LC_real_period_exists Mc hMconj; "),
    "LC14c": after_M(inst(a_text, "cyclic"),
                     CONJ + "obtain ⟨aR, haR, hcyc⟩ := FullBSDQ.LC_real_periods_cyclic Mc hMconj; "),
    "LC14d": after_M(inst(a_text, "tcont"), "have hFc := FullBSDQ.LC_tail_continuous %s %s; " % (F, INT)),
    "LC14e": after_M(inst(a_text, "curvewp"), "have hXM := FullBSDQ.LC_torus_eq_curve_wp C τ hCE σ Mc hMs; "),
    "LC14f": after_M(inst(a_text, "turnmc"),
                     "have hturnM := FullBSDQ.LC_turning_curve_lattice C τ hCE σ Mc hMs; "),
    "LC14g": after_M(inst(a_text, "offmc"), "have hoffM := FullBSDQ.LC_off_curve_lattice C τ hCE σ Mc hMs; "),
    "LC14h": after_M(inst(a_text, "sign"), "have hsign := @FullBSDQ.LC_sign_const_on_Ioo; "),
}
for k in outs:
    if os.path.exists(k + "_fullBSD_Q.lean"):
        sys.exit("REFUSED: %s exists" % k)
for k, text in outs.items():
    io.open(k + "_fullBSD_Q.lean", "w", encoding="utf-8", newline="\n").write(text)
    print("WROTE", k + "_fullBSD_Q.lean", text.count("\ntheorem LC_"))
