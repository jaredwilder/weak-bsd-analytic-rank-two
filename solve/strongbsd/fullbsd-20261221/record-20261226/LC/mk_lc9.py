"""LC9a / LC9b / LC9c: three routes written inside LC8's two lattice statements (whole proof of fullBSD_Q each).
 LC9a  (B): the period integral lands in the curve's lattice once it is a rational multiple of a real s0 whose
            double 2*u*s0 is a lattice point (the half-period form the torus period equation produces).
 LC9b  (C): the statement for S follows from the same statement for the Gamma0 loop gamma1 already in context
            (Manin's Hecke identity through anchor_ratio_via_S with Omega := Re{S}_f, q := 1).
 LC9c  (C): on top of LC9b, the real-part statement for gamma1 follows from the COMPLEX statement for every
            Gamma0 loop (u * symbol gamma f in Q*tau + Q), through conj_symbol_gamma0.
usage (from solve-strongbsd-20261221): python LC/mk_lc9.py"""
import io, os, sys
src = "LC8_fullBSD_Q.lean"
t = io.open(src, encoding="utf-8").read()
U = "((σ.c.u : ℂˣ) : ℂ)"
CR = "(C.map (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace))"
OM = "(2 * ∫ (x : ℝ), %s.realPeriodIntegrand x : ℝ)" % CR
SYM = "OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol"
LAT = "(OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).lattice"
RHS = "(m : ℂ) * (τ : ℂ) + (n : ℂ)"

oldB = "have hB : ∃ m n : ℚ, %s * (%s : ℂ) = %s := ?Q2a_period_integral_in_curve_lattice; " % (U, OM, RHS)
oldC = ("have hC : ∃ m n : ℚ, %s * (((%s ModularGroup.S f).re : ℝ) : ℂ) = %s := "
        "?Q2a_form_period_in_curve_lattice; ") % (U, SYM, RHS)
assert t.count(oldB) == 1 and t.count(oldC) == 1, (t.count(oldB), t.count(oldC))

newB = (
    "have hB1 : ∃ s0 : ℝ, 2 * (%(U)s * (s0 : ℂ)) ∈ %(LAT)s ∧ ∃ k : ℚ, %(OM)s = (k : ℝ) * s0 := "
    "?Q2a_integral_is_rational_multiple_of_real_half_period; "
    "have hB : ∃ m n : ℚ, %(U)s * (%(OM)s : ℂ) = %(RHS)s := (by "
    "obtain ⟨s0, hmem, k, hk⟩ := hB1; "
    "obtain ⟨a, b, hab⟩ := OAI.NumberTheory.Transcendence.MixedTate.Elliptic.mem_lat.mp hmem; "
    "refine ⟨k * a / 2, k * b / 2, ?_⟩; "
    "rw [hk]; push_cast; linear_combination (-(k : ℂ) / 2) * hab); "
) % dict(U=U, OM=OM, RHS=RHS, LAT=LAT)

G1 = "(((%s γ1 f).re : ℝ) : ℂ)" % SYM
S1 = "(((%s ModularGroup.S f).re : ℝ) : ℂ)" % SYM
manin = (
    "obtain ⟨q1, hq1⟩ := anchor_ratio_via_S C f hfa hf1 γ1 hγ1 h0 ((%(SYM)s ModularGroup.S f).re) 1 (by simp) hS0; "
    "have hq1ne : q1 ≠ 0 := (fun h => h0 (by rw [hq1, h]; simp)); "
) % dict(SYM=SYM)
fromC1 = (
    "have hC : ∃ m n : ℚ, %(U)s * %(S1)s = %(RHS)s := (by "
    "obtain ⟨m, n, hmn⟩ := hC1; "
    "have hq1c : (q1 : ℂ) ≠ 0 := (by exact_mod_cast hq1ne); "
    "have e : %(G1)s = (q1 : ℂ) * %(S1)s := (by exact_mod_cast hq1); "
    "rw [e] at hmn; "
    "refine ⟨m / q1, n / q1, ?_⟩; "
    "push_cast; field_simp; linear_combination hmn); "
) % dict(U=U, S1=S1, G1=G1, RHS=RHS)
newC_b = manin + (
    "have hC1 : ∃ m n : ℚ, %(U)s * %(G1)s = %(RHS)s := ?Q2a_gamma0_loop_period_in_curve_lattice; "
) % dict(U=U, G1=G1, RHS=RHS) + fromC1
newC_c = manin + (
    "have hLat : ∀ γ ∈ CongruenceSubgroup.Gamma0 f.level, ∃ m n : ℚ, %(U)s * %(SYM)s γ f = %(RHS)s := "
    "?Q2a_form_lattice_in_curve_lattice; "
    "have hC1 : ∃ m n : ℚ, %(U)s * %(G1)s = %(RHS)s := (by "
    "obtain ⟨γ', hγ', hc⟩ := FullBSDQ.S5Period.conj_symbol_gamma0 f C hfa hf1 γ1 hγ1; "
    "obtain ⟨m, n, h1⟩ := hLat γ1 hγ1; "
    "obtain ⟨m', n', h2⟩ := hLat γ' hγ'; "
    "refine ⟨(m + m') / 2, (n + n') / 2, ?_⟩; "
    "rw [Complex.re_eq_add_conj, hc]; push_cast; linear_combination h1 / 2 + h2 / 2); "
) % dict(U=U, G1=G1, RHS=RHS, SYM=SYM) + fromC1

outs = {
    "LC9a_fullBSD_Q.lean": t.replace(oldB, newB),
    "LC9b_fullBSD_Q.lean": t.replace(oldC, newC_b),
    "LC9c_fullBSD_Q.lean": t.replace(oldC, newC_c),
}
for name, text in outs.items():
    if os.path.exists(name):
        sys.exit("REFUSED: %s exists" % name)
for name, text in outs.items():
    io.open(name, "w", encoding="utf-8", newline="\n").write(text)
    print("WROTE", name)
