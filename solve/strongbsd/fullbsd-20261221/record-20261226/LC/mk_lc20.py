"""LC20a .. LC20h (step 15, /jspace): eight different statements, each of which PROVES the rank-0 lattice goal in
the kernel. F = the library's primitive of the newform (ePrimitive f), gamma1 = the Gamma0(N) loop already in the
proof (nonzero real symbol), Mc = the curve's own lattice, aR = its smallest positive real period.
 a ONE POINT        the curve point (wp, wp') of p*F is unchanged by gamma1 at a single t0
 b TWO POINTS, x    the x-coordinate alone is unchanged at two points whose parameters are separated
 c y ALONE          wp'(p*F) is unchanged by gamma1 on the half-plane (pole of order 3)
 d NEAR THE CUSP    wp(p*F) is unchanged by gamma1 eventually as Im t -> infinity
 e FULL LATTICE     p * symbol(delta) in Mc for every delta in Gamma0(N)
 f TORSION          n * symbol(gamma1) in Mc for a nonzero integer n
 g REAL POINT       2 d Re symbol(gamma1) is a real lattice point of Mc          (base LC17a)
 h L-VALUE          2 d Re symbol(S) is a real lattice point of Mc               (base LC17a)
usage (from solve-strongbsd-20261221): python -u LC/mk_lc20.py"""
import io, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lc_install, mk_bundle

names, text = mk_bundle.bundle()
BUNDLE = "namespace FullBSDQ.LC\n\n" + text + "\nend FullBSDQ.LC\n"
baseC, _ = lc_install.install(io.open("LC17c_fullBSD_Q.lean", encoding="utf-8").read(), BUNDLE)
baseA, _ = lc_install.install(io.open("LC17a_fullBSD_Q.lean", encoding="utf-8").read(), BUNDLE)

MOD = "OAI.NumberTheory.Transcendence.MixedTate.Modular"
SYM = MOD + ".symbol"
EP = "%s.ePrimitive (f : UpperHalfPlane → ℂ)" % MOD
G0 = "CongruenceSubgroup.Gamma0 f.level"
INV = "(FullBSDQ.S5Period.inv_gamma0' f hf1)"
LAT = ("∃ δ ∈ %(G0)s, (%(SYM)s δ f).re ≠ 0 ∧ ∃ c : ℚ, c ≠ 0 ∧ (c : ℂ) * %(SYM)s δ f ∈ Mc.lattice"
       % dict(G0=G0, SYM=SYM))
oldC = ("have hLat1 : %s := "
        "?Q2a_some_Gamma0_loop_with_nonzero_real_symbol_has_a_rational_multiple_in_the_lattice_of_the_curve; " % LAT)
assert baseC.count(oldC) == 1, baseC.count(oldC)
ANCH = "∃ q : ℚ, (%s γ1 f).re = (q : ℝ) * aR" % SYM
oldA = "have hA' : %s := ?Q2a_real_symbol_is_rational_multiple_of_the_real_period; " % ANCH
assert baseA.count(oldA) == 1, baseA.count(oldA)


def P(t):       # parameter p * F(t)
    return "(p : ℂ) * %s %s" % (EP, t)


def viaC(stmt, hole, pat, term):
    return baseC.replace(oldC, "have hX : %s := ?%s; have hLat1 : %s := (by obtain %s := hX; exact %s); "
                         % (stmt, hole, LAT, pat, term))


outs = {}
outs["LC20a"] = viaC(
    "∃ p : ℚ, p ≠ 0 ∧ ∃ t0 : UpperHalfPlane, %(a)s ∉ Mc.lattice ∧ %(b)s ∉ Mc.lattice ∧ "
    "Mc.weierstrassP (%(b)s) = Mc.weierstrassP (%(a)s) ∧ "
    "Mc.derivWeierstrassP (%(b)s) = Mc.derivWeierstrassP (%(a)s)" % dict(a=P("t0"), b=P("(γ1 • t0)")),
    "Q2a_the_curve_point_of_the_primitive_is_unchanged_by_gamma1_at_one_point",
    "⟨p, hp, t0, a0, b0, e, d⟩",
    "⟨γ1, hγ1, h0, p, hp, FullBSDQ.LC_lattice_of_point_invariance f %s Mc p γ1 hγ1 t0 a0 b0 e d⟩" % INV)
outs["LC20b"] = viaC(
    "∃ p : ℚ, p ≠ 0 ∧ ∃ t0 t1 : UpperHalfPlane, %(a0)s ∉ Mc.lattice ∧ %(b0)s ∉ Mc.lattice ∧ "
    "%(a1)s ∉ Mc.lattice ∧ %(b1)s ∉ Mc.lattice ∧ 2 * (p : ℂ) * (%(EP)s t0 - %(EP)s t1) ∉ Mc.lattice ∧ "
    "Mc.weierstrassP (%(b0)s) = Mc.weierstrassP (%(a0)s) ∧ Mc.weierstrassP (%(b1)s) = Mc.weierstrassP (%(a1)s)"
    % dict(a0=P("t0"), b0=P("(γ1 • t0)"), a1=P("t1"), b1=P("(γ1 • t1)"), EP=EP),
    "Q2a_the_x_coordinate_of_the_primitive_is_unchanged_by_gamma1_at_two_separated_points",
    "⟨p, hp, t0, t1, a0, b0, a1, b1, hsep, e0, e1⟩",
    "⟨γ1, hγ1, h0, p, hp, FullBSDQ.LC_lattice_of_two_x f %s Mc p γ1 hγ1 t0 t1 a0 b0 a1 b1 hsep e0 e1⟩" % INV)
outs["LC20c"] = viaC(
    "∃ p : ℚ, p ≠ 0 ∧ ∀ t : UpperHalfPlane, Mc.derivWeierstrassP (%(b)s) = Mc.derivWeierstrassP (%(a)s)"
    % dict(a=P("t"), b=P("(γ1 • t)")),
    "Q2a_the_y_coordinate_of_the_primitive_is_unchanged_by_gamma1",
    "⟨p, hp, hall⟩",
    "⟨γ1, hγ1, h0, p, hp, FullBSDQ.LC_lattice_of_y_invariance f %s Mc p hp γ1 hγ1 hall⟩" % INV)
outs["LC20d"] = viaC(
    "∃ p : ℚ, p ≠ 0 ∧ Filter.Eventually (fun t : UpperHalfPlane => "
    "Mc.weierstrassP (%(b)s) = Mc.weierstrassP (%(a)s)) UpperHalfPlane.atImInfty" % dict(a=P("t"), b=P("(γ1 • t)")),
    "Q2a_the_x_coordinate_of_the_primitive_is_unchanged_by_gamma1_near_the_cusp",
    "⟨p, hp, hev⟩",
    "⟨γ1, hγ1, h0, p, hp, FullBSDQ.LC_lattice_of_x_invariance_eventually f %s Mc p hp γ1 hγ1 hev⟩" % INV)
outs["LC20e"] = viaC(
    "∃ p : ℚ, p ≠ 0 ∧ ∀ δ ∈ %(G0)s, (p : ℂ) * %(SYM)s δ f ∈ Mc.lattice" % dict(G0=G0, SYM=SYM),
    "Q2a_a_rational_multiple_of_every_Gamma0_symbol_lies_in_the_lattice_of_the_curve",
    "⟨p, hp, hall⟩",
    "⟨γ1, hγ1, h0, p, hp, hall γ1 hγ1⟩")
outs["LC20f"] = viaC(
    "∃ n : ℤ, n ≠ 0 ∧ (n : ℂ) * %(SYM)s γ1 f ∈ Mc.lattice" % dict(SYM=SYM),
    "Q2a_an_integer_multiple_of_the_symbol_of_gamma1_lies_in_the_lattice_of_the_curve",
    "⟨n, hn, hmem⟩",
    "⟨γ1, hγ1, h0, (n : ℚ), Int.cast_ne_zero.mpr hn, (by rw [Rat.cast_intCast]; exact hmem)⟩")
outs["LC20g"] = baseA.replace(oldA, (
    "have hR : ∃ d : ℚ, d ≠ 0 ∧ ((2 * (d : ℝ) * (%(SYM)s γ1 f).re : ℝ) : ℂ) ∈ Mc.lattice := "
    "?Q2a_twice_a_rational_multiple_of_the_real_symbol_of_gamma1_is_a_real_lattice_point_of_the_curve; "
    "have hA' : %(ANCH)s := (by obtain ⟨d, hd, hmem⟩ := hR; "
    "exact FullBSDQ.LC_re_rat_of_real_point Mc aR hcyc _ d hd hmem); ") % dict(SYM=SYM, ANCH=ANCH))
outs["LC20h"] = baseA.replace(oldA, (
    "have hR : ∃ d : ℚ, d ≠ 0 ∧ ((2 * (d : ℝ) * (%(SYM)s ModularGroup.S f).re : ℝ) : ℂ) ∈ Mc.lattice := "
    "?Q2a_twice_a_rational_multiple_of_the_real_symbol_of_S_is_a_real_lattice_point_of_the_curve; "
    "have hA' : %(ANCH)s := (by obtain ⟨d, hd, hmem⟩ := hR; "
    "obtain ⟨q, hq⟩ := FullBSDQ.LC_re_rat_of_real_point Mc aR hcyc _ d hd hmem; "
    "exact ⟨q1 * q, by rw [hq1, hq]; push_cast; ring⟩); ") % dict(SYM=SYM, ANCH=ANCH))

for stem in outs:
    if os.path.exists(stem + "_fullBSD_Q.lean"):
        sys.exit("REFUSED: %s exists" % stem)
for stem, t in outs.items():
    assert "?Q2a_some_Gamma0_loop" not in t or stem in ("LC20g", "LC20h"), stem
    io.open(stem + "_fullBSD_Q.lean", "w", encoding="utf-8", newline="\n").write(t)
    print("WROTE", stem, t.count("\ntheorem LC_"))
