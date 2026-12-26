"""LC19a / LC19b / LC19c (step 14) from LC17c + the whole clean bundle (59 theorems).
The function F of LC18c is now THE LIBRARY'S OWN PRIMITIVE of the newform (ePrimitive f: F' = 2 pi i f, F -> 0 at
i*infinity, F(delta . t) = F(t) + symbol(delta) for delta in Gamma0(N)). Each file PROVES the lattice comparison from:
 LC19a: x-coordinate wp(m F) unchanged by some Gamma0 loop at points with F != 0 arbitrarily high
        (LC_lattice_of_x_invariance_high)
 LC19b: x-coordinate wp(m F) unchanged by some Gamma0 loop with nonzero real symbol, on the whole half-plane
        (LC_lattice_of_x_invariance: non-vanishing of F at the cusp PROVED, LC_primitive_frequently_ne_zero)
 LC19c: x-coordinate wp(m F) unchanged by the ONE loop gamma1 already in the proof (its real symbol is nonzero)
usage (from solve-strongbsd-20261221): python -u LC/mk_lc19.py"""
import io, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lc_install, mk_bundle

base = io.open("LC17c_fullBSD_Q.lean", encoding="utf-8").read()
names, text = mk_bundle.bundle()
base, installed = lc_install.install(base, "namespace FullBSDQ.LC\n\n" + text + "\nend FullBSDQ.LC\n")

MOD = "OAI.NumberTheory.Transcendence.MixedTate.Modular"
SYM = MOD + ".symbol"
EP = "%s.ePrimitive (f : UpperHalfPlane → ℂ)" % MOD
G0 = "CongruenceSubgroup.Gamma0 f.level"
INV = "(FullBSDQ.S5Period.inv_gamma0' f hf1)"
LAT = ("∃ δ ∈ %(G0)s, (%(SYM)s δ f).re ≠ 0 ∧ ∃ c : ℚ, c ≠ 0 ∧ (c : ℂ) * %(SYM)s δ f ∈ Mc.lattice"
       % dict(G0=G0, SYM=SYM))
old = ("have hLat1 : %s := "
       "?Q2a_some_Gamma0_loop_with_nonzero_real_symbol_has_a_rational_multiple_in_the_lattice_of_the_curve; " % LAT)
assert base.count(old) == 1, base.count(old)


def xinv(loop):
    return ("Mc.weierstrassP ((m : ℂ) * %(EP)s (%(g)s • t)) = Mc.weierstrassP ((m : ℂ) * %(EP)s t)"
            % dict(EP=EP, g=loop))


a = base.replace(old, (
    "have hX : ∃ m : ℚ, m ≠ 0 ∧ ∃ δ ∈ %(G0)s, (%(SYM)s δ f).re ≠ 0 ∧ "
    "Filter.Frequently (fun t : UpperHalfPlane => %(EP)s t ≠ 0 ∧ %(X)s) UpperHalfPlane.atImInfty := "
    "?Q2a_x_coordinate_of_the_primitive_is_unchanged_by_a_loop_at_points_arbitrarily_high; "
    "have hLat1 : %(LAT)s := (by "
    "obtain ⟨m, hm, δ, hδ, hδ0, hfr⟩ := hX; "
    "exact ⟨δ, hδ, hδ0, m, hm, FullBSDQ.LC_lattice_of_x_invariance_high f %(INV)s Mc m hm δ hδ hfr⟩); "
) % dict(G0=G0, SYM=SYM, EP=EP, X=xinv("δ"), LAT=LAT, INV=INV))

b = base.replace(old, (
    "have hX : ∃ m : ℚ, m ≠ 0 ∧ ∃ δ ∈ %(G0)s, (%(SYM)s δ f).re ≠ 0 ∧ ∀ t : UpperHalfPlane, %(X)s := "
    "?Q2a_x_coordinate_of_the_primitive_is_unchanged_by_a_loop_with_nonzero_real_symbol; "
    "have hLat1 : %(LAT)s := (by "
    "obtain ⟨m, hm, δ, hδ, hδ0, hall⟩ := hX; "
    "exact ⟨δ, hδ, hδ0, m, hm, FullBSDQ.LC_lattice_of_x_invariance f %(INV)s Mc m hm δ hδ hall⟩); "
) % dict(G0=G0, SYM=SYM, X=xinv("δ"), LAT=LAT, INV=INV))

c = base.replace(old, (
    "have hX : ∃ m : ℚ, m ≠ 0 ∧ ∀ t : UpperHalfPlane, %(X)s := "
    "?Q2a_x_coordinate_of_the_primitive_is_unchanged_by_the_loop_gamma1; "
    "have hLat1 : %(LAT)s := (by "
    "obtain ⟨m, hm, hall⟩ := hX; "
    "exact ⟨γ1, hγ1, h0, m, hm, FullBSDQ.LC_lattice_of_x_invariance f %(INV)s Mc m hm γ1 hγ1 hall⟩); "
) % dict(X=xinv("γ1"), LAT=LAT, INV=INV))

outs = {"LC19a_fullBSD_Q.lean": a, "LC19b_fullBSD_Q.lean": b, "LC19c_fullBSD_Q.lean": c}
for name in outs:
    if os.path.exists(name):
        sys.exit("REFUSED: %s exists" % name)
for name, t in outs.items():
    io.open(name, "w", encoding="utf-8", newline="\n").write(t)
    print("WROTE", name, t.count("\ntheorem LC_"))
