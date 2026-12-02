import HeegnerOrientedIdeals31
import Mathlib
/-!
EXPLICIT TWO-GENERATOR CM N-IDEALS ON ACTUAL E2605 CONDUCTOR.
Strengthens our kernel-CRT/product proof with the concrete ideal
presentation I_±=(N, ω-r_±), ω²-ω+8=0. Their product equals (N)
and their conjugacy is genuine ideal arithmetic, not proxies.
All membership proofs are checked with integer divisibility and
quadratic algebra ring multiplication, no GZK premise.
-/
namespace GPT6GZKFullStrike
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem cm_eval_ker_div_iff (r:ℤ)
    (hr:((r:ℤ):ConductorResidues)^2-
         ((r:ℤ):ConductorResidues)+8=0)
    (z:CMOrder31) :
    z ∈ RingHom.ker (cmEvalHom (r:ConductorResidues) hr) ↔
      (E2605_Conductor:ℤ) ∣ z.re+r*z.im := by
  rw [RingHom.mem_ker]
  change ((z.re:ConductorResidues)+
    (z.im:ConductorResidues)*(r:ConductorResidues)=0) ↔ _
  have hcast :
      ((z.re:ConductorResidues)+
        (z.im:ConductorResidues)*(r:ConductorResidues)) =
      ((z.re+r*z.im:ℤ):ConductorResidues) := by
    push_cast
    ring
  rw [hcast]
  exact ZMod.intCast_zmod_eq_zero_iff_dvd _ _

private theorem cm_eval_ker_eq_span_pair (r:ℤ)
    (hr:((r:ℤ):ConductorResidues)^2-
         ((r:ℤ):ConductorResidues)+8=0) :
    RingHom.ker (cmEvalHom (r:ConductorResidues) hr) =
    Ideal.span {(E2605_Conductor:CMOrder31),
        cmOmega - (r:CMOrder31)} := by
  ext z
  constructor
  · intro hz
    obtain ⟨k,hk⟩ := (cm_eval_ker_div_iff r hr z).mp hz
    apply Ideal.mem_span_pair.mpr
    refine ⟨(⟨k,0⟩:CMOrder31),
      (⟨z.im,0⟩:CMOrder31), ?_⟩
    apply QuadraticAlgebra.ext
    · simp [cmOmega, QuadraticAlgebra.re_add,
        QuadraticAlgebra.re_mul,QuadraticAlgebra.re_sub,
        QuadraticAlgebra.re_natCast,QuadraticAlgebra.im_natCast,
        QuadraticAlgebra.re_intCast,QuadraticAlgebra.im_intCast]
      nlinarith [hk]
    · simp [cmOmega, QuadraticAlgebra.im_add,
        QuadraticAlgebra.im_mul,QuadraticAlgebra.im_sub,
        QuadraticAlgebra.re_natCast,QuadraticAlgebra.im_natCast,
        QuadraticAlgebra.re_intCast,QuadraticAlgebra.im_intCast]
  · intro hz
    obtain ⟨u,v,huv⟩ := Ideal.mem_span_pair.mp hz
    have hg : (E2605_Conductor:CMOrder31) ∈
        RingHom.ker (cmEvalHom (r:ConductorResidues) hr) := by
      rw [cm_eval_ker_div_iff]
      simp only [QuadraticAlgebra.re_natCast,QuadraticAlgebra.im_natCast,
        QuadraticAlgebra.re_intCast,QuadraticAlgebra.im_intCast,
        mul_zero,add_zero]
      exact dvd_refl _
    have hb : (cmOmega-(r:CMOrder31)) ∈
        RingHom.ker (cmEvalHom (r:ConductorResidues) hr) := by
      rw [cm_eval_ker_div_iff]
      simp [cmOmega, QuadraticAlgebra.re_sub,
        QuadraticAlgebra.im_sub,
        QuadraticAlgebra.re_intCast,QuadraticAlgebra.im_intCast]
    have hh := (RingHom.ker (cmEvalHom (r:ConductorResidues) hr)).add_mem
      ((RingHom.ker (cmEvalHom (r:ConductorResidues) hr)).mul_mem_left u hg)
      ((RingHom.ker (cmEvalHom (r:ConductorResidues) hr)).mul_mem_left v hb)
    simpa only [huv] using hh

theorem oriented_plus_explicit_generators :
    orientedPlusIdeal =
    Ideal.span {(E2605_Conductor:CMOrder31),
        cmOmega-(13195432:CMOrder31)} := by
  change RingHom.ker (cmEvalHom cmRootPlus cm_root_plus_polynomial) = _
  exact cm_eval_ker_eq_span_pair 13195432 cm_root_plus_polynomial

theorem oriented_minus_explicit_generators :
    orientedMinusIdeal =
    Ideal.span {(E2605_Conductor:CMOrder31),
        cmOmega-(203957369:CMOrder31)} := by
  change RingHom.ker (cmEvalHom cmRootMinus cm_root_minus_polynomial) = _
  exact cm_eval_ker_eq_span_pair 203957369 cm_root_minus_polynomial

theorem two_explicit_heegner_ideals_multiply_to_scalar_N :
    Ideal.span {(E2605_Conductor:CMOrder31),
      cmOmega-(13195432:CMOrder31)} *
    Ideal.span {(E2605_Conductor:CMOrder31),
      cmOmega-(203957369:CMOrder31)} =
      Ideal.span {(E2605_Conductor:CMOrder31)} := by
  rw [←oriented_plus_explicit_generators,
    ←oriented_minus_explicit_generators]
  exact oriented_ideals_product_conductor

#print axioms oriented_plus_explicit_generators
#print axioms oriented_minus_explicit_generators
#print axioms two_explicit_heegner_ideals_multiply_to_scalar_N
end GPT6GZKFullStrike
