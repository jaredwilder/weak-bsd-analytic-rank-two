"""LC18a / LC18b / LC18c (step 13) from LC17c + the whole clean bundle (56 theorems).
Each one PROVES the lattice comparison (LC17c's hole) from a different statement about the curve's own functions:
 LC18a: PERIOD FORM. c * symbol(delta) is a period of the curve's wp at points arbitrarily close to the pole
        (LC_period_of_frequently: z^2 wp(z) -> 1 at the pole, z^2 wp(z + w) -> 0 off the lattice).
 LC18b: POINT FORM. The points of the curve with parameters z and z + c * symbol(delta) coincide (same wp and
        same wp'), for one z                              (LC_lattice_of_point_pair, on the library's cubic_inj).
 LC18c: CUSP FORM. A function F on the upper half-plane with F -> 0 at i*infinity and F(delta . t) = F(t) + symbol(delta)
        (the library's primitive has both: IsPrimitive.infinity, Global.move) whose x-coordinate wp(c F) takes
        the same value at delta . t as at t, at points with F != 0 arbitrarily high   (LC_lattice_of_cusp_invariance).
usage (from solve-strongbsd-20261221): python -u LC/mk_lc18.py"""
import io, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lc_install, mk_bundle

base = io.open("LC17c_fullBSD_Q.lean", encoding="utf-8").read()
names, text = mk_bundle.bundle()
base, installed = lc_install.install(base, "namespace FullBSDQ.LC\n\n" + text + "\nend FullBSDQ.LC\n")

SYM = "OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol"
G0 = "CongruenceSubgroup.Gamma0 f.level"
LAT = ("∃ δ ∈ %(G0)s, (%(SYM)s δ f).re ≠ 0 ∧ ∃ c : ℚ, c ≠ 0 ∧ (c : ℂ) * %(SYM)s δ f ∈ Mc.lattice"
       % dict(G0=G0, SYM=SYM))
old = ("have hLat1 : %s := "
       "?Q2a_some_Gamma0_loop_with_nonzero_real_symbol_has_a_rational_multiple_in_the_lattice_of_the_curve; " % LAT)
assert base.count(old) == 1, base.count(old)

W = "(c : ℂ) * %s δ f" % SYM
a = base.replace(old, (
    "have hPer : ∃ c : ℚ, c ≠ 0 ∧ ∃ δ ∈ %(G0)s, (%(SYM)s δ f).re ≠ 0 ∧ "
    "Filter.Frequently (fun z : ℂ => Mc.weierstrassP (z + %(W)s) = Mc.weierstrassP z) (nhdsWithin (0 : ℂ) {0}ᶜ) := "
    "?Q2a_rational_multiple_of_a_symbol_is_a_period_of_the_curve_wp_near_its_pole; "
    "have hLat1 : %(LAT)s := (by "
    "obtain ⟨c, hc, δ, hδ, hδ0, hfr⟩ := hPer; "
    "exact ⟨δ, hδ, hδ0, c, hc, FullBSDQ.LC_period_of_frequently Mc _ hfr⟩); "
) % dict(G0=G0, SYM=SYM, W=W, LAT=LAT))

b = base.replace(old, (
    "have hPt : ∃ c : ℚ, c ≠ 0 ∧ ∃ δ ∈ %(G0)s, (%(SYM)s δ f).re ≠ 0 ∧ "
    "∃ z : ℂ, z ∉ Mc.lattice ∧ z + %(W)s ∉ Mc.lattice ∧ "
    "Mc.weierstrassP (z + %(W)s) = Mc.weierstrassP z ∧ "
    "Mc.derivWeierstrassP (z + %(W)s) = Mc.derivWeierstrassP z := "
    "?Q2a_two_parameters_differing_by_a_rational_multiple_of_a_symbol_give_the_same_point_of_the_curve; "
    "have hLat1 : %(LAT)s := (by "
    "obtain ⟨c, hc, δ, hδ, hδ0, z, hz, hzw, e, d⟩ := hPt; "
    "exact ⟨δ, hδ, hδ0, c, hc, FullBSDQ.LC_lattice_of_point_pair Mc z _ hz hzw e d⟩); "
) % dict(G0=G0, SYM=SYM, W=W, LAT=LAT))

c = base.replace(old, (
    "have hCusp : ∃ c : ℚ, c ≠ 0 ∧ ∃ δ ∈ %(G0)s, (%(SYM)s δ f).re ≠ 0 ∧ "
    "∃ F : UpperHalfPlane → ℂ, Filter.Tendsto F UpperHalfPlane.atImInfty (nhds 0) ∧ "
    "(∀ t : UpperHalfPlane, F (δ • t) = F t + %(SYM)s δ f) ∧ "
    "Filter.Frequently (fun t : UpperHalfPlane => F t ≠ 0 ∧ "
    "Mc.weierstrassP ((c : ℂ) * F (δ • t)) = Mc.weierstrassP ((c : ℂ) * F t)) UpperHalfPlane.atImInfty := "
    "?Q2a_x_coordinate_of_the_modular_parametrization_is_invariant_under_a_loop_near_the_cusp; "
    "have hLat1 : %(LAT)s := (by "
    "obtain ⟨c, hc, δ, hδ, hδ0, F, hF, hmove, hfr⟩ := hCusp; "
    "exact ⟨δ, hδ, hδ0, c, hc, FullBSDQ.LC_lattice_of_cusp_invariance UpperHalfPlane.atImInfty Mc _ (c : ℂ) "
    "(Rat.cast_ne_zero.mpr hc) F (fun t => F (δ • t)) hF hmove hfr⟩); "
) % dict(G0=G0, SYM=SYM, LAT=LAT))

outs = {"LC18a_fullBSD_Q.lean": a, "LC18b_fullBSD_Q.lean": b, "LC18c_fullBSD_Q.lean": c}
for name in outs:
    if os.path.exists(name):
        sys.exit("REFUSED: %s exists" % name)
for name, t in outs.items():
    io.open(name, "w", encoding="utf-8", newline="\n").write(t)
    print("WROTE", name, t.count("\ntheorem LC_"))
