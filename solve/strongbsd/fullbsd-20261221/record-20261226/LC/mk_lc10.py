"""LC10a / LC10b / LC10c on the merged base (LC9c + LC9a's half-period reduction), whole proof of fullBSD_Q each.
 LC10a: installs LC_tail_deriv (the tail of the period integral is differentiable, F' = -integrand) and states it for
        the curve's own integrand inside the lattice goal.
 LC10b: the complex lattice statement for every Gamma0 loop is PROVED from two anchors (one real, one imaginary)
        through re_ratio_rat and im_ratio_rat.
 LC10c: installs LC_conj_indep + LC_conj_pair_exists (the conjugate lattice) and brings the conjugate pair of the
        standard lattice into the lattice goal.
usage (from solve-strongbsd-20261221): python LC/mk_lc10.py"""
import io, os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__))))
import lc_install

t = io.open("LC9c_fullBSD_Q.lean", encoding="utf-8").read()
U = "((σ.c.u : ℂˣ) : ℂ)"
CR = "(C.map (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace))"
OM = "(2 * ∫ (x : ℝ), %s.realPeriodIntegrand x : ℝ)" % CR
SYM = "OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol"
LAT = "(OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).lattice"
RHS = "(m : ℂ) * (τ : ℂ) + (n : ℂ)"
oldB = "have hB : ∃ m n : ℚ, %s * (%s : ℂ) = %s := ?Q2a_period_integral_in_curve_lattice; " % (U, OM, RHS)
newB = (
    "have hB1 : ∃ s0 : ℝ, 2 * (%(U)s * (s0 : ℂ)) ∈ %(LAT)s ∧ ∃ k : ℚ, %(OM)s = (k : ℝ) * s0 := "
    "?Q2a_integral_is_rational_multiple_of_real_half_period; "
    "have hB : ∃ m n : ℚ, %(U)s * (%(OM)s : ℂ) = %(RHS)s := (by "
    "obtain ⟨s0, hmem, k, hk⟩ := hB1; "
    "obtain ⟨a, b, hab⟩ := OAI.NumberTheory.Transcendence.MixedTate.Elliptic.mem_lat.mp hmem; "
    "refine ⟨k * a / 2, k * b / 2, ?_⟩; "
    "rw [hk]; push_cast; linear_combination (-(k : ℂ) / 2) * hab); "
) % dict(U=U, OM=OM, RHS=RHS, LAT=LAT)
assert t.count(oldB) == 1, t.count(oldB)
base = t.replace(oldB, newB)
anchorB = "have hB1 : ∃ s0 : ℝ, "
assert base.count(anchorB) == 1

# LC10a
fI = "%s.realPeriodIntegrand" % CR
insA = ("have hFd : ∀ a x : ℝ, MeasureTheory.IntegrableOn %(f)s (Set.Ioi a) → a < x → ContinuousAt %(f)s x → "
        "StronglyMeasurableAtFilter %(f)s (nhds x) → "
        "HasDerivAt (fun y : ℝ => ∫ t in Set.Ioi y, %(f)s t) (-(%(f)s x)) x := "
        "(fun a x h1 h2 h3 h4 => FullBSDQ.LC_tail_deriv _ a x h1 h2 h3 h4); ") % dict(f=fI)
a_text, a_names = lc_install.install(base.replace(anchorB, insA + anchorB),
                                     io.open("LC/probe_tail.lean", encoding="utf-8").read())

# LC10b
oldLat = ("have hLat : ∀ γ ∈ CongruenceSubgroup.Gamma0 f.level, ∃ m n : ℚ, %(U)s * %(SYM)s γ f = %(RHS)s := "
          "?Q2a_form_lattice_in_curve_lattice; ") % dict(U=U, SYM=SYM, RHS=RHS)
assert base.count(oldLat) == 1, base.count(oldLat)
G1 = "(((%s γ1 f).re : ℝ) : ℂ)" % SYM
newLat = (
    "have hRe : ∃ m n : ℚ, %(U)s * %(G1)s = %(RHS)s := ?Q2a_real_anchor_in_curve_lattice; "
    "have hIm : (∀ γ ∈ CongruenceSubgroup.Gamma0 f.level, (%(SYM)s γ f).im = 0) ∨ "
    "∃ γ2 ∈ CongruenceSubgroup.Gamma0 f.level, (%(SYM)s γ2 f).im ≠ 0 ∧ "
    "∃ m n : ℚ, %(U)s * (Complex.I * (((%(SYM)s γ2 f).im : ℝ) : ℂ)) = %(RHS)s := "
    "?Q2a_imaginary_anchor_in_curve_lattice; "
    "have hLat : ∀ γ ∈ CongruenceSubgroup.Gamma0 f.level, ∃ m n : ℚ, %(U)s * %(SYM)s γ f = %(RHS)s := (by "
    "intro γ hγ; "
    "obtain ⟨m1, n1, hmn1⟩ := hRe; "
    "obtain ⟨q, hq⟩ := FullBSDQ.S5Period.re_ratio_rat f C hfa hf1 γ γ1 hγ hγ1 h0; "
    "have hdecomp : %(SYM)s γ f = (((%(SYM)s γ f).re : ℝ) : ℂ) + Complex.I * (((%(SYM)s γ f).im : ℝ) : ℂ) := "
    "(by rw [mul_comm]; exact (Complex.re_add_im _).symm); "
    "rcases hIm with hz | ⟨γ2, hγ2, h2, m2, n2, hmn2⟩; "
    "· refine ⟨q * m1, q * n1, ?_⟩; rw [hdecomp, hz γ hγ, hq]; push_cast; linear_combination (q : ℂ) * hmn1; "
    "· obtain ⟨q', hq'⟩ := FullBSDQ.S5Period.im_ratio_rat f C hfa hf1 γ γ2 hγ hγ2 h2; "
    "refine ⟨q * m1 + q' * m2, q * n1 + q' * n2, ?_⟩; rw [hdecomp, hq, hq']; push_cast; "
    "linear_combination (q : ℂ) * hmn1 + (q' : ℂ) * hmn2); "
) % dict(U=U, SYM=SYM, RHS=RHS, G1=G1)
b_text = base.replace(oldLat, newLat)

# LC10c
insC = ("obtain ⟨Lc, hLc1, hLc2, hLcmem⟩ := FullBSDQ.LC_conj_pair_exists "
        "(OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ); ")
c_text, c_names = lc_install.install(base.replace(anchorB, insC + anchorB),
                                     io.open("LC/probe_conj.lean", encoding="utf-8").read())

outs = {"LC10a_fullBSD_Q.lean": a_text, "LC10b_fullBSD_Q.lean": b_text, "LC10c_fullBSD_Q.lean": c_text}
for name in outs:
    if os.path.exists(name):
        sys.exit("REFUSED: %s exists" % name)
for name, text in outs.items():
    io.open(name, "w", encoding="utf-8", newline="\n").write(text)
    print("WROTE", name)
print("installed:", a_names, c_names)
