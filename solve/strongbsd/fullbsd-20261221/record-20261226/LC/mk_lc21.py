"""LC21a / LC21b / LC21c (step 16, /thinkbigger) from LC17a + the whole clean bundle (66 theorems).
Each one PROVES the anchor (Re symbol(gamma1) = q * aR) from a statement of a different kind:
 LC21a: GALOIS-FIXED FORM. Re symbol(gamma1) / aR is fixed by every field automorphism g of C,
        written g(x) * aR = x * g(aR)                           (LC_re_rat_of_galois_fixed on exists_rat_of_fixed)
 LC21b: NO NEWFORM. Some L-function L of the curve has d * L(1) in the curve's own lattice, d a nonzero rational
        (the in-file period_link turns L(1) into symbol(S); the Manin step carries S to gamma1)
 LC21c: NO NEWFORM, GALOIS-FIXED. Some L-function L of the curve has L(1) / aR fixed by every automorphism of C.
usage (from solve-strongbsd-20261221): python -u LC/mk_lc21.py"""
import io, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lc_install, mk_bundle

names, text = mk_bundle.bundle()
base, _ = lc_install.install(io.open("LC17a_fullBSD_Q.lean", encoding="utf-8").read(),
                             "namespace FullBSDQ.LC\n\n" + text + "\nend FullBSDQ.LC\n")
SYM = "OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol"
ISL = "OAI.NumberTheory.EllipticRank.IsLFunction"
LINK = "FullBSDQ.Formalizer.PeriodLink.period_link"
ANCH = "∃ q : ℚ, (%s γ1 f).re = (q : ℝ) * aR" % SYM
old = "have hA' : %s := ?Q2a_real_symbol_is_rational_multiple_of_the_real_period; " % ANCH
assert base.count(old) == 1, base.count(old)
X = "(((%s γ1 f).re : ℝ) : ℂ)" % SYM
SRE = "(%s ModularGroup.S f).re" % SYM

a = base.replace(old, (
    "have hG : ∀ g : ℂ ≃+* ℂ, g %(X)s * (aR : ℂ) = %(X)s * g (aR : ℂ) := "
    "?Q2a_real_symbol_over_real_period_is_fixed_by_every_automorphism_of_the_complex_numbers; "
    "have hA' : %(ANCH)s := (by obtain ⟨q, hq⟩ := FullBSDQ.LC_re_rat_of_galois_fixed _ aR haR.ne' hG; "
    "rw [Complex.ofReal_re] at hq; exact ⟨q, hq⟩); ") % dict(X=X, ANCH=ANCH))

b = base.replace(old, (
    "have hLv : ∃ d : ℚ, d ≠ 0 ∧ ∃ L : ℂ → ℂ, %(ISL)s C L ∧ (d : ℂ) * L 1 ∈ Mc.lattice := "
    "?Q2a_a_rational_multiple_of_the_L_value_at_1_lies_in_the_lattice_of_the_curve; "
    "have hA' : %(ANCH)s := (by obtain ⟨d, hd, L, hL, hmem⟩ := hLv; "
    "rw [%(LINK)s C f hfa L hL] at hmem; "
    "obtain ⟨q, hq⟩ := FullBSDQ.LC_re_rat_of_lattice Mc hMconj aR hcyc _ d hd hmem; "
    "exact ⟨q1 * q, by rw [hq1, hq]; push_cast; ring⟩); ") % dict(ISL=ISL, LINK=LINK, ANCH=ANCH))

c = base.replace(old, (
    "have hLg : ∃ L : ℂ → ℂ, %(ISL)s C L ∧ ∀ g : ℂ ≃+* ℂ, g (L 1) * (aR : ℂ) = L 1 * g (aR : ℂ) := "
    "?Q2a_the_L_value_at_1_over_the_real_period_is_fixed_by_every_automorphism_of_the_complex_numbers; "
    "have hA' : %(ANCH)s := (by obtain ⟨L, hL, hg⟩ := hLg; "
    "obtain ⟨q, hq⟩ := FullBSDQ.LC_re_rat_of_galois_fixed (L 1) aR haR.ne' hg; "
    "rw [%(LINK)s C f hfa L hL] at hq; "
    "exact ⟨q1 * q, by rw [hq1, hq]; push_cast; ring⟩); ") % dict(ISL=ISL, LINK=LINK, ANCH=ANCH))

outs = {"LC21a": a, "LC21b": b, "LC21c": c}
for stem in outs:
    if os.path.exists(stem + "_fullBSD_Q.lean"):
        sys.exit("REFUSED: %s exists" % stem)
for stem, t in outs.items():
    io.open(stem + "_fullBSD_Q.lean", "w", encoding="utf-8", newline="\n").write(t)
    print("WROTE", stem, t.count("\ntheorem LC_"))
