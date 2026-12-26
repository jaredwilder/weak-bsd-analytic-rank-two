"""LC2c = LC2b with the Galois-fixed statement stated as its own `have` (the hole under a binder broke elaboration).
usage (from solve-strongbsd-20261221): python LC/mk_lc2c.py"""
import io, os, sys
src, dst = "LC2b_fullBSD_Q.lean", "LC2c_fullBSD_Q.lean"
if os.path.exists(dst):
    sys.exit("REFUSED: %s exists" % dst)
t = io.open(src, encoding="utf-8").read()
CR = "(C.map (NumberField.InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace))"
SYM = "(OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol ModularGroup.S f)"
Z = "(((%s.re : ℝ) : ℂ) / ((2 * ∫ (x : ℝ), %s.realPeriodIntegrand x : ℝ) : ℂ))" % (SYM, CR)
old = ("obtain ⟨q, hq⟩ := OAI.NumberTheory.ShaFiniteness.exists_rat_of_fixed "
       "(z := ((%s.re : ℝ) : ℂ) / ((2 * ∫ (x : ℝ), %s.realPeriodIntegrand x : ℝ) : ℂ)) "
       "(fun g => ?Q2a_ratio_fixed_by_aut); ") % (SYM, CR)
assert t.count(old) == 1, t.count(old)
new = ("have hfix : ∀ g : ℂ ≃+* ℂ, g %s = %s := ?Q2a_ratio_fixed_by_aut; "
       "obtain ⟨q, hq⟩ := OAI.NumberTheory.ShaFiniteness.exists_rat_of_fixed (z := %s) hfix; ") % (Z, Z, Z)
io.open(dst, "w", encoding="utf-8", newline="\n").write(t.replace(old, new))
print("WROTE", dst)
