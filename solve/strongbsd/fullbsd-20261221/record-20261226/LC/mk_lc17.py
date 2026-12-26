"""LC17a / LC17b / LC17c (step 12) from LC16a + the whole clean bundle (52 theorems).
 LC17a: THE COUNT IS CLOSED. The period integral below the largest root is PROVED to be 0 or the tail
        (LC_below_zero_or_tail: one real root / three real roots by 2-torsion translation), so the whole
        period integral is 1 or 2 half-periods. The lattice hole keeps only the anchor.
 LC17b: LC17a + the anchor is PROVED from lattice comparison for the loop gamma1:
        exists c : Q, c != 0, c * symbol gamma1 f in the curve's lattice      (LC_re_rat_of_lattice)
 LC17c: LC17a + the anchor is PROVED from lattice comparison for ANY ONE Gamma0 loop with nonzero real symbol
        (LC_re_rat_of_lattice + the Galois-plane rationality re_ratio_rat).
usage (from solve-strongbsd-20261221): python -u LC/mk_lc17.py"""
import io, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lc_install, mk_bundle

base = io.open("LC16a_fullBSD_Q.lean", encoding="utf-8").read()
names, text = mk_bundle.bundle()
base, installed = lc_install.install(base, "namespace FullBSDQ.LC\n\n" + text + "\nend FullBSDQ.LC\n")

U = "((σ.c.u : ℂˣ) : ℂ)"
PHI = "(NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)"
CR = "(C.map %s)" % PHI
F = "%s.realPeriodIntegrand" % CR
EL = "OAI.NumberTheory.Transcendence.MixedTate.Elliptic"
SYM = "OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol"
XA = "(%s ^ 2 * (%s.stdPair τ).weierstrassP (%s * ((aR / 2 : ℝ) : ℂ)) + σ.c.r).re" % (U, EL, U)
RR = sys.argv[1] if len(sys.argv) > 1 else "re_ratio_rat"

oldRest = ("have hRest : ∃ k : ℚ, (∫ x in Set.Iic %(XA)s, %(F)s x) = (k : ℝ) * (aR / 2) := "
           "?Q2a_integral_below_the_largest_root_is_rational_multiple_of_the_half_period; ") % dict(XA=XA, F=F)
assert base.count(oldRest) == 1, base.count(oldRest)
newRest = (
    "have hRest : ∃ k : ℚ, (∫ x in Set.Iic %(XA)s, %(F)s x) = (k : ℝ) * (aR / 2) := (by "
    "rcases FullBSDQ.LC_below_zero_or_tail %(CR)s %(XA)s "
    "(FullBSDQ.LC_turning_value_is_root C τ hCE σ Mc hMs aR haR hcyc %(PHI)s) "
    "(fun x hx => FullBSDQ.LC_psi_pos_above C τ hCE σ Mc hMs aR haR hcyc %(PHI)s x hx) "
    "(by rw [WeierstrassCurve.map_Δ]; exact (map_ne_zero _).mpr C.isUnit_Δ.ne_zero) with h | h; "
    "exact ⟨0, by rw [h]; simp⟩; "
    "exact ⟨1, by rw [h, hTail]; simp⟩); "
) % dict(XA=XA, F=F, CR=CR, PHI=PHI)
a = base.replace(oldRest, newRest)

oldA = ("have hA' : ∃ q : ℚ, (%(SYM)s γ1 f).re = (q : ℝ) * aR := "
        "?Q2a_real_symbol_is_rational_multiple_of_the_real_period; ") % dict(SYM=SYM)
assert a.count(oldA) == 1, a.count(oldA)
b = a.replace(oldA, (
    "have hLat : ∃ c : ℚ, c ≠ 0 ∧ (c : ℂ) * %(SYM)s γ1 f ∈ Mc.lattice := "
    "?Q2a_rational_multiple_of_the_modular_symbol_lies_in_the_lattice_of_the_curve; "
    "have hA' : ∃ q : ℚ, (%(SYM)s γ1 f).re = (q : ℝ) * aR := (by "
    "obtain ⟨c, hc, hmem⟩ := hLat; "
    "exact FullBSDQ.LC_re_rat_of_lattice Mc hMconj aR hcyc _ c hc hmem); "
) % dict(SYM=SYM))
c = a.replace(oldA, (
    "have hLat1 : ∃ δ ∈ CongruenceSubgroup.Gamma0 f.level, (%(SYM)s δ f).re ≠ 0 ∧ "
    "∃ c : ℚ, c ≠ 0 ∧ (c : ℂ) * %(SYM)s δ f ∈ Mc.lattice := "
    "?Q2a_some_Gamma0_loop_with_nonzero_real_symbol_has_a_rational_multiple_in_the_lattice_of_the_curve; "
    "have hA' : ∃ q : ℚ, (%(SYM)s γ1 f).re = (q : ℝ) * aR := (by "
    "obtain ⟨δ, hδ, hδ0, c, hc, hmem⟩ := hLat1; "
    "obtain ⟨q, hq⟩ := FullBSDQ.LC_re_rat_of_lattice Mc hMconj aR hcyc _ c hc hmem; "
    "obtain ⟨q2, hq2⟩ := %(RR)s f _ hfa hf1 γ1 δ hγ1 hδ hδ0; "
    "exact ⟨q2 * q, by rw [hq2, hq]; push_cast; ring⟩); "
) % dict(SYM=SYM, RR=RR))

outs = {"LC17a_fullBSD_Q.lean": a, "LC17b_fullBSD_Q.lean": b, "LC17c_fullBSD_Q.lean": c}
for name in outs:
    if os.path.exists(name):
        sys.exit("REFUSED: %s exists" % name)
for name, t in outs.items():
    io.open(name, "w", encoding="utf-8", newline="\n").write(t)
    print("WROTE", name, t.count("\ntheorem LC_"))
