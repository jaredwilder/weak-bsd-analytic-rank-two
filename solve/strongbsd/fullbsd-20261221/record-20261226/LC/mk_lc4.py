"""LC4 = LC2a + the Weierstrass equation of the torus point substituted into the cubic identity:
for z off the lattice, Psi2Sq_C(u^2 x + r) = u^6 (2y)^2 at the point (x, y) = wp(z).
usage (from solve-strongbsd-20261221): python LC/mk_lc4.py"""
import io, os, sys
src, dst = "LC2a_fullBSD_Q.lean", "LC4_fullBSD_Q.lean"
if os.path.exists(dst):
    sys.exit("REFUSED: %s exists" % dst)
t = io.open(src, encoding="utf-8").read()
old = "refine ?Q2a_S_ratio_on_torus_cubic)"
assert t.count(old) == 1, t.count(old)
EC = "OAI.NumberTheory.Transcendence.Modularity.EC"
U = "((σ.c.u : ℂˣ) : ℂ)"
new = ("have hB1 : ∀ z : ℂ, z ∉ OAI.NumberTheory.Transcendence.MixedTate.Elliptic.lat τ → ∃ x y : ℂ, "
       "Polynomial.eval (%(U)s ^ 2 * x + σ.c.r) (C.map (algebraMap ℚ ℂ)).Ψ₂Sq = %(U)s ^ 6 * (2 * y) ^ 2 := "
       "(fun z hz => ⟨_, _, by rw [hΨ, (%(EC)s.short_eqn τ _ _).mp (%(EC)s.wp_eqn hz)]⟩); "
       "refine ?Q2a_S_ratio_on_torus_wp)") % dict(EC=EC, U=U)
t = t.replace(old, new)
io.open(dst, "w", encoding="utf-8", newline="\n").write(t)
print("WROTE", dst)
