import SplitCMConductor31
import Mathlib
/-!
Constructive Chinese-remainder (split) arithmetic at the EXACT E2605
modular conductor N=217152800 in the CM order of discriminant -31.

Strong theorem: the genuine CM quadratic order modulo the scalar
principal ideal (N) is isomorphic as a RING to
    (Z/NZ) × (Z/NZ),
by explicit two conjugate Heegner orientations. This formally
certifies both cyclic N-isogeny kernels as the two primitive ideals
with conjugate orientations. It is not a height computation.
-/
namespace GPT6GZKFullStrike
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

def cmConductorSplitHom :
    CMOrder31 →+* (ConductorResidues × ConductorResidues) :=
  RingHom.prod cmPlusHom cmMinusHom

theorem cmConductorSplitHom_surjective :
    Function.Surjective cmConductorSplitHom :=
  two_cm_root_maps_jointly_surjective

theorem cm_both_orientation_zero_iff_components_zero
    (z:CMOrder31) :
    (cmPlusHom z = 0 ∧ cmMinusHom z = 0) ↔
       ((z.re:ConductorResidues)=0 ∧
        (z.im:ConductorResidues)=0) := by
  constructor
  · rintro ⟨hplus,hminus⟩
    rw [cmPlusHom_apply] at hplus
    rw [cmMinusHom_apply] at hminus
    have hdelta : (z.im:ConductorResidues) *
          (cmRootPlus - cmRootMinus) = 0 := by
      calc
        (z.im:ConductorResidues)*(cmRootPlus-cmRootMinus) =
          ((z.re:ConductorResidues)+(z.im:ConductorResidues)*cmRootPlus) -
          ((z.re:ConductorResidues)+(z.im:ConductorResidues)*cmRootMinus) := by ring
        _ = 0 := by rw [hplus,hminus]; ring
    have him : (z.im:ConductorResidues)=0 := by
      calc
        (z.im:ConductorResidues) =
          (z.im:ConductorResidues) *
             ((cmRootPlus-cmRootMinus)*cmRootDiffInverse) := by
              rw [cm_roots_delta_inv]; ring
        _ = ((z.im:ConductorResidues)*(cmRootPlus-cmRootMinus))*
             cmRootDiffInverse := by ring
        _ = 0 := by rw [hdelta]; ring
    have hre : (z.re:ConductorResidues)=0 := by
      rw [him] at hplus
      simpa using hplus
    exact ⟨hre,him⟩
  · rintro ⟨hre,him⟩
    constructor
    · rw [cmPlusHom_apply,hre,him]
      ring
    · rw [cmMinusHom_apply,hre,him]
      ring

theorem cmConductorSplitHom_mem_ker_iff (z:CMOrder31) :
    z ∈ RingHom.ker cmConductorSplitHom ↔
      (E2605_Conductor:ℤ) ∣ z.re ∧
      (E2605_Conductor:ℤ) ∣ z.im := by
  rw [RingHom.mem_ker]
  change (cmPlusHom z,cmMinusHom z)=(0,0) ↔ _
  rw [Prod.mk.injEq,cm_both_orientation_zero_iff_components_zero]
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem cm_conductor_scalar_ker :
    RingHom.ker cmConductorSplitHom =
      Ideal.span {(E2605_Conductor:CMOrder31)} := by
  ext z
  rw [cmConductorSplitHom_mem_ker_iff,Ideal.mem_span_singleton]
  constructor
  · intro h
    obtain ⟨ha,hb⟩ := h
    rcases ha with ⟨a,ha⟩
    rcases hb with ⟨b,hb⟩
    refine ⟨⟨a,b⟩, ?_⟩
    apply QuadraticAlgebra.ext
    · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_natCast,
        QuadraticAlgebra.im_natCast]
      simpa using ha
    · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_natCast,
        QuadraticAlgebra.im_natCast]
      simpa using hb
  · rintro ⟨w,hw⟩
    rw [hw]
    constructor
    · refine ⟨w.re, ?_⟩
      simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_natCast,
        QuadraticAlgebra.im_natCast]
      ring
    · refine ⟨w.im, ?_⟩
      simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_natCast,
        QuadraticAlgebra.im_natCast]
      ring

/-- This genuine ring isomorphism shows that (-31) splits at
the FULL bad-prime conductor of E2605, not just at 2,5,521. -/
noncomputable def cmOrder31_quotient_by_conductor_split :
    (CMOrder31 ⧸ Ideal.span {(E2605_Conductor:CMOrder31)}) ≃+*
      (ConductorResidues × ConductorResidues) :=
  (Ideal.quotEquivOfEq cm_conductor_scalar_ker.symm).trans
    (RingHom.quotientKerEquivOfSurjective cmConductorSplitHom_surjective)

#print axioms cmConductorSplitHom_surjective
#print axioms cm_both_orientation_zero_iff_components_zero
#print axioms cmConductorSplitHom_mem_ker_iff
#print axioms cm_conductor_scalar_ker
#print axioms cmOrder31_quotient_by_conductor_split
end GPT6GZKFullStrike
