"""LC16a / LC16b / LC16c (step 11) from LC15b + the whole clean bundle.
 LC16a: the anchor is PROVED from its form against the curve's real period itself:
        Re symbol gamma1 = q * aR   (aR = smallest positive real period of the curve's lattice),
        using the count (whole integral = k * aR/2) and positivity of the period integral.
 LC16b: LC16a + the part below the largest root is PROVED from a dichotomy:
        the cubic is <= 0 on (-inf, e0]   OR   that part equals aR/2      (LC_rest_zero_of_nonpos)
 LC16c: LC16b + the first branch is PROVED from the sign of one discriminant:
        (e0 + b2/4)^2 - 4 (e0^2 + b2 e0/4 + b4/2) < 0                 (LC_cubic_factor, LC_psi_nonpos_below)
usage (from solve-strongbsd-20261221): python -u LC/mk_lc16.py"""
import io, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lc_install, mk_bundle

base = io.open("LC15b_fullBSD_Q.lean", encoding="utf-8").read()
names, text = mk_bundle.bundle()
base, installed = lc_install.install(base, "namespace FullBSDQ.LC\n\n" + text + "\nend FullBSDQ.LC\n")

U = "((σ.c.u : ℂˣ) : ℂ)"
PHI = "(NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)"
CR = "(C.map %s)" % PHI
F = "%s.realPeriodIntegrand" % CR
EL = "OAI.NumberTheory.Transcendence.MixedTate.Elliptic"
SYM = "OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol"
XA = "(%s ^ 2 * (%s.stdPair τ).weierstrassP (%s * ((aR / 2 : ℝ) : ℂ)) + σ.c.r).re" % (U, EL, U)

oldA = ("have hA : ∃ q : ℚ, (%(SYM)s γ1 f).re = (q : ℝ) * (2 * ∫ (x : ℝ), %(F)s x) := "
        "?Q2a_real_symbol_is_rational_multiple_of_the_period_integral; ") % dict(SYM=SYM, F=F)
assert base.count(oldA) == 1, base.count(oldA)
newA = (
    "have hA' : ∃ q : ℚ, (%(SYM)s γ1 f).re = (q : ℝ) * aR := "
    "?Q2a_real_symbol_is_rational_multiple_of_the_real_period; "
    "have hA : ∃ q : ℚ, (%(SYM)s γ1 f).re = (q : ℝ) * (2 * ∫ (x : ℝ), %(F)s x) := (by "
    "obtain ⟨q, hq⟩ := hA'; obtain ⟨k, hk⟩ := hCount; "
    "have hk0 : (k : ℝ) ≠ 0 := (by intro h0; rw [hk, h0, zero_mul] at hΩpos; simp at hΩpos); "
    "refine ⟨q / k, ?_⟩; rw [hq, hk]; push_cast; field_simp); "
) % dict(SYM=SYM, F=F)
a = base.replace(oldA, newA)

oldRest = ("have hRest : ∃ k : ℚ, (∫ x in Set.Iic %(XA)s, %(F)s x) = (k : ℝ) * (aR / 2) := "
           "?Q2a_integral_below_the_largest_root_is_rational_multiple_of_the_half_period; ") % dict(XA=XA, F=F)
assert a.count(oldRest) == 1, a.count(oldRest)
DICH = ("(∀ x ≤ %(XA)s, Polynomial.eval x %(CR)s.Ψ₂Sq ≤ 0) ∨ "
        "(∫ x in Set.Iic %(XA)s, %(F)s x) = aR / 2") % dict(XA=XA, CR=CR, F=F)
restFromDich = (
    "have hRest : ∃ k : ℚ, (∫ x in Set.Iic %(XA)s, %(F)s x) = (k : ℝ) * (aR / 2) := (by "
    "rcases hDich with h | h; "
    "exact ⟨0, by rw [FullBSDQ.LC_rest_zero_of_nonpos %(CR)s %(XA)s h]; simp⟩; "
    "exact ⟨1, by rw [h]; simp⟩); "
) % dict(XA=XA, F=F, CR=CR)
b = a.replace(oldRest, ("have hDich : %s := "
                        "?Q2a_cubic_nonpositive_below_the_largest_root_or_integral_below_is_the_half_period; "
                        % DICH) + restFromDich)
DISC = ("(%(XA)s + %(CR)s.b₂ / 4) ^ 2 - 4 * (%(XA)s ^ 2 + %(CR)s.b₂ * %(XA)s / 4 + %(CR)s.b₄ / 2) < 0"
        % dict(XA=XA, CR=CR))
c = a.replace(oldRest, (
    "have hroot := FullBSDQ.LC_turning_value_is_root C τ hCE σ Mc hMs aR haR hcyc %(PHI)s; "
    "have hDich2 : (%(DISC)s) ∨ (∫ x in Set.Iic %(XA)s, %(F)s x) = aR / 2 := "
    "?Q2a_one_real_root_or_the_integral_below_is_the_half_period; "
    "have hDich : %(DICH)s := (by rcases hDich2 with h | h; "
    "exact Or.inl (fun x hx => FullBSDQ.LC_psi_nonpos_below %(CR)s %(XA)s hroot h x hx); "
    "exact Or.inr h); "
) % dict(PHI=PHI, DISC=DISC, XA=XA, F=F, DICH=DICH, CR=CR) + restFromDich)

outs = {"LC16a_fullBSD_Q.lean": a, "LC16b_fullBSD_Q.lean": b, "LC16c_fullBSD_Q.lean": c}
for name in outs:
    if os.path.exists(name):
        sys.exit("REFUSED: %s exists" % name)
for name, t in outs.items():
    io.open(name, "w", encoding="utf-8", newline="\n").write(t)
    print("WROTE", name, t.count("\ntheorem LC_"))
