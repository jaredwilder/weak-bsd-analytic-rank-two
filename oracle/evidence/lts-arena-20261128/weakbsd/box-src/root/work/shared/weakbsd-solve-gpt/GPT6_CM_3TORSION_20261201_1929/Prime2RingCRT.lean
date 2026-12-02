import PrimeCRT2
import Mathlib
/-!
EXACT quadratic CM ring residue CRT at the SPLIT prime 2:
 O_{-31}/(2) =~ F2 × F2. This goes beyond two nonprincipal
ideal equations, canonically realizing the full semisimple quotient.
-/
namespace GPT6CMClass31
open GPT6GZKFullStrike
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

def primeTwoPairHom : CMOrder31 →+* (ZMod 2 × ZMod 2) :=
  RingHom.prod evalMod2 evalMod2One

theorem primeTwoPairHom_surjective : Function.Surjective primeTwoPairHom := by
  rintro ⟨u,v⟩
  obtain ⟨a,ha⟩ := ZMod.intCast_surjective u
  obtain ⟨b,hb⟩ := ZMod.intCast_surjective (v-u)
  refine ⟨(⟨a,b⟩:CMOrder31), ?_⟩
  apply Prod.ext
  · change (a:ZMod 2)=u
    exact ha
  · change ((a+b:ℤ):ZMod 2)=v
    push_cast
    rw [ha,hb]
    ring

theorem primeTwoPairHom_kernel :
  RingHom.ker primeTwoPairHom = Ideal.span {(2:CMOrder31)} := by
  rw [← conjugate_prime_intersection_two]
  ext z
  change (evalMod2 z,evalMod2One z) = (0,0) ↔
    z∈primeTwoIdeal ∧ z∈conjugatePrimeTwoIdeal
  simp [primeTwoIdeal,conjugatePrimeTwoIdeal]

/-- Full ring isomorphism: the -31 integer quadratic order modulo two
splits as the product of two fields, with the two maximal ideals
being exactly the two orientation kernels. -/
noncomputable def splitModTwo :
    (CMOrder31 ⧸ Ideal.span {(2:CMOrder31)}) ≃+* (ZMod 2 × ZMod 2) := by
  rw [← primeTwoPairHom_kernel]
  exact RingHom.quotientKerEquivOfSurjective primeTwoPairHom_surjective

#print axioms primeTwoPairHom_surjective
#print axioms primeTwoPairHom_kernel
#print axioms splitModTwo
end GPT6CMClass31
