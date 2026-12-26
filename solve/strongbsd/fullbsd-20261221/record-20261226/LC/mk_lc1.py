"""LC1: inside Q2a_S_ratio, bring the curve's complex torus into the proof (exists_short + unif), then leave
the kernel's goal on the torus.  usage: python LC/mk_lc1.py  (run from solve-strongbsd-20261221)"""
import io, os, sys
src, dst = "LC0_fullBSD_Q.lean", "LC1_fullBSD_Q.lean"
if os.path.exists(dst):
    sys.exit("REFUSED: %s exists" % dst)
t = io.open(src, encoding="utf-8").read()
old = "(by refine ?Q2a_S_ratio)"
assert t.count(old) == 1, t.count(old)
EC = "OAI.NumberTheory.Transcendence.Modularity.EC"
new = ("(by haveI hCE : (C.map (algebraMap ℚ ℂ)).IsElliptic := inferInstance; "
       "obtain ⟨τ, ⟨σ⟩⟩ := %s.exists_short (⟨C.map (algebraMap ℚ ℂ)⟩ : %s ℂ); "
       "have hker : ∀ z : ℂ, %s.unif τ z = 0 ↔ z ∈ OAI.NumberTheory.Transcendence.MixedTate.Elliptic.lat τ := "
       "fun z => %s.unif_zero τ; "
       "have hsurj := %s.unif_surjective τ; "
       "refine ?Q2a_S_ratio_on_torus)") % (EC, EC, EC, EC, EC)
io.open(dst, "w", encoding="utf-8", newline="\n").write(t.replace(old, new))
print("WROTE", dst)
