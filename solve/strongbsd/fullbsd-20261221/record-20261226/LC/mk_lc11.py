"""LC11a / LC11b / LC11c (step 6): head = LC9b (rank 0 from the REAL anchor only) + the half-period statement split
into its two true parts, whole proof of fullBSD_Q each.
 LC11a: the half-period statement is PROVED from: the tail integral over (e, inf) equals a real s0 with 2*u*s0 in the
        lattice, and the whole integral is a rational multiple of that tail.
 LC11b: LC11a + helpers LC_tail_deriv, LC_integrand_tail_deriv, LC_tail_along (the tail integral carried along a real
        decreasing solution of the period equation has derivative exactly 1), stated for the curve in the goal.
 LC11c: LC11b + helper LC_tail_length (the period integral between two torus points equals the distance between
        their parameters), stated for the curve in the goal.
usage (from solve-strongbsd-20261221): python -u LC/mk_lc11.py"""
import io, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lc_install

t = io.open("LC9b_fullBSD_Q.lean", encoding="utf-8").read()
U = "((σ.c.u : ℂˣ) : ℂ)"
CR = "(C.map (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace))"
F = "%s.realPeriodIntegrand" % CR
OM = "(2 * ∫ (x : ℝ), %s x : ℝ)" % F
LAT = "(OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).lattice"
RHS = "(m : ℂ) * (τ : ℂ) + (n : ℂ)"
INT = ("(FullBSDTower.realPeriodIntegrand_integrable %s (by rw [WeierstrassCurve.map_Δ]; "
       "exact (map_ne_zero _).mpr C.isUnit_Δ.ne_zero))") % CR
oldB = "have hB : ∃ m n : ℚ, %s * (%s : ℂ) = %s := ?Q2a_period_integral_in_curve_lattice; " % (U, OM, RHS)
assert t.count(oldB) == 1, t.count(oldB)
newB = (
    "have hB2 : ∃ (e s0 : ℝ) (k : ℚ), 2 * (%(U)s * (s0 : ℂ)) ∈ %(LAT)s ∧ "
    "(∫ x in Set.Ioi e, %(F)s x) = s0 ∧ (∫ (x : ℝ), %(F)s x) = (k : ℝ) * ∫ x in Set.Ioi e, %(F)s x := "
    "?Q2a_tail_is_half_period_and_whole_is_rational_multiple_of_tail; "
    "have hB1 : ∃ s0 : ℝ, 2 * (%(U)s * (s0 : ℂ)) ∈ %(LAT)s ∧ ∃ k : ℚ, %(OM)s = (k : ℝ) * s0 := (by "
    "obtain ⟨e, s0, k, hmem, htail, hwhole⟩ := hB2; "
    "refine ⟨s0, hmem, 2 * k, ?_⟩; rw [hwhole, htail]; push_cast; ring); "
    "have hB : ∃ m n : ℚ, %(U)s * (%(OM)s : ℂ) = %(RHS)s := (by "
    "obtain ⟨s0, hmem, k, hk⟩ := hB1; "
    "obtain ⟨a, b, hab⟩ := OAI.NumberTheory.Transcendence.MixedTate.Elliptic.mem_lat.mp hmem; "
    "refine ⟨k * a / 2, k * b / 2, ?_⟩; "
    "rw [hk]; push_cast; linear_combination (-(k : ℂ) / 2) * hab); "
) % dict(U=U, OM=OM, RHS=RHS, LAT=LAT, F=F)
base = t.replace(oldB, newB)
anchor = "have hB2 : ∃ (e s0 : ℝ) (k : ℚ), "
assert base.count(anchor) == 1
body = io.open("LC/probe_along.lean", encoding="utf-8").read()

insB = "have hAlong := FullBSDQ.LC_tail_along %s %s; " % (CR, INT)
b_text, b_names = lc_install.install(base.replace(anchor, insB + anchor), body, skip=("tail_length",))
insC = insB + "have hLen := FullBSDQ.LC_tail_length %s %s; " % (CR, INT)
c_text, c_names = lc_install.install(base.replace(anchor, insC + anchor), body)

outs = {"LC11a_fullBSD_Q.lean": base, "LC11b_fullBSD_Q.lean": b_text, "LC11c_fullBSD_Q.lean": c_text}
for name in outs:
    if os.path.exists(name):
        sys.exit("REFUSED: %s exists" % name)
for name, text in outs.items():
    io.open(name, "w", encoding="utf-8", newline="\n").write(text)
    print("WROTE", name)
print("installed b:", b_names, " c:", c_names)
