import CMArithmetic31
import Mathlib
/-!
EXACT prime-to-each-other oriented CM Heegner level-N ideals:
I_+ = ker(ω↦r+ mod N), I_- = ker(ω↦r- mod N).
Both are genuine ideals in O_K=Z[(1+sqrt(-31))/2],
are comaximal; their INTERSECTION and PRODUCT are EXACTLY
the full conductor principal ideal (N), in the integral CM order.
CM Galois conjugation exchanges the two. This constructs the true
Heegner local oriented cyclic level structures, not a GZ formula.
-/
namespace GPT6GZKFullStrike
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

def orientedPlusIdeal : Ideal CMOrder31 := RingHom.ker cmPlusHom
def orientedMinusIdeal : Ideal CMOrder31 := RingHom.ker cmMinusHom

theorem oriented_ideals_comaximal :
    orientedPlusIdeal ⊔ orientedMinusIdeal = ⊤ := by
  obtain ⟨z,hz⟩ := cmConductorSplitHom_surjective
    ((1:ConductorResidues),(0:ConductorResidues))
  have hz1 : cmPlusHom z = 1 := congrArg Prod.fst hz
  have hz0 : cmMinusHom z = 0 := congrArg Prod.snd hz
  apply (Ideal.eq_top_iff_one _).mpr
  apply Submodule.mem_sup.mpr
  refine ⟨1-z, ?_, z, ?_, by ring⟩
  · change 1-z ∈ RingHom.ker cmPlusHom
    rw [RingHom.mem_ker]
    change cmPlusHom (1-z) = 0
    rw [map_sub,map_one,hz1,sub_self]
  · exact (RingHom.mem_ker).2 hz0

theorem oriented_ideals_intersect_conductor :
    orientedPlusIdeal ⊓ orientedMinusIdeal =
      Ideal.span {(E2605_Conductor:CMOrder31)} := by
  ext z
  constructor
  · intro h
    obtain ⟨hp,hm⟩ := (Submodule.mem_inf).mp h
    have hprod : z ∈ RingHom.ker cmConductorSplitHom := by
      rw [RingHom.mem_ker]
      change (cmPlusHom z,cmMinusHom z)=(0,0)
      rw [Prod.mk.injEq]
      exact ⟨(RingHom.mem_ker).mp hp,(RingHom.mem_ker).mp hm⟩
    rwa [cm_conductor_scalar_ker] at hprod
  · intro h
    have hprod : z ∈ RingHom.ker cmConductorSplitHom := by
      rwa [cm_conductor_scalar_ker]
    rw [RingHom.mem_ker] at hprod
    change (cmPlusHom z,cmMinusHom z)=(0,0) at hprod
    have hp : cmPlusHom z = 0 := congrArg Prod.fst hprod
    have hm : cmMinusHom z = 0 := congrArg Prod.snd hprod
    apply Submodule.mem_inf.mpr
    exact ⟨(RingHom.mem_ker).mpr hp,(RingHom.mem_ker).mpr hm⟩

theorem oriented_ideals_product_conductor :
    orientedPlusIdeal * orientedMinusIdeal =
      Ideal.span {(E2605_Conductor:CMOrder31)} := by
  rw [Ideal.mul_eq_inf_of_coprime oriented_ideals_comaximal]
  exact oriented_ideals_intersect_conductor

theorem cmConjugation_interchanges_heegner_ideal_membership
    (z:CMOrder31) :
    z ∈ orientedPlusIdeal ↔ cmConjugate z ∈ orientedMinusIdeal := by
  simp only [orientedPlusIdeal,orientedMinusIdeal,RingHom.mem_ker,
    cmConj_sends_minus_to_plus]

theorem cmConjugation_interchanges_other_orientation
    (z:CMOrder31) :
    z ∈ orientedMinusIdeal ↔ cmConjugate z ∈ orientedPlusIdeal := by
  simp only [orientedPlusIdeal,orientedMinusIdeal,RingHom.mem_ker,
    cmConj_sends_plus_to_minus]

#print axioms oriented_ideals_comaximal
#print axioms oriented_ideals_intersect_conductor
#print axioms oriented_ideals_product_conductor
#print axioms cmConjugation_interchanges_heegner_ideal_membership
#print axioms cmConjugation_interchanges_other_orientation
end GPT6GZKFullStrike
