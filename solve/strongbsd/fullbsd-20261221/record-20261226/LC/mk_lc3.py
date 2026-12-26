"""LC3 = LC2c with the first lines of the Galois argument written inside Q2a_ratio_fixed_by_aut:
the automorphism acts on {S}_f inside its own plane (symbols_gal_plane), the ratio is split by map_div.
usage (from solve-strongbsd-20261221): python LC/mk_lc3.py"""
import io, os, sys
src, dst = "LC2c_fullBSD_Q.lean", "LC3_fullBSD_Q.lean"
if os.path.exists(dst):
    sys.exit("REFUSED: %s exists" % dst)
t = io.open(src, encoding="utf-8").read()
old = ":= ?Q2a_ratio_fixed_by_aut; "
assert t.count(old) == 1, t.count(old)
new = (":= (by intro g; "
       "have hg : ∀ x : ℚ, g (algebraMap ℚ ℂ x) = algebraMap ℚ ℂ x := "
       "(fun x => by rw [eq_ratCast (algebraMap ℚ ℂ) x, map_ratCast]); "
       "obtain ⟨a, b, h⟩ := FullBSDQ.S5Period.symbols_gal_plane f C hfa (AlgEquiv.ofRingEquiv (f := g) hg); "
       "have hS := h ModularGroup.S; rw [AlgEquiv.ofRingEquiv_apply] at hS; "
       "rw [map_div₀]; "
       "refine ?Q2a_aut_scales_period); ")
io.open(dst, "w", encoding="utf-8", newline="\n").write(t.replace(old, new))
print("WROTE", dst)
