import HeegnerConductorCRT
import Mathlib
/-!
Second hard arithmetic layer for a concrete Gross-Zagier/Heegner path:
actual CM order of Q(sqrt(-31)), exact field conjugation,
multiplicative norm, absence of norm-two algebraic integers,
explicit norm-eight algebraic integer omega, conjugacy of oriented
level-217152800 ideal kernels.

These facts support class number three / Heegner CM trace, but do NOT
prove GZK or L'(E2605,1)=0. All theorems below must compile with
only standard axioms.
-/
namespace GPT6GZKFullStrike
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

def cmConjugate (x:CMOrder31) : CMOrder31 :=
  ⟨x.re+x.im, -x.im⟩

theorem cmConjugate_involutive :
    Function.Involutive cmConjugate := by
  intro x
  apply QuadraticAlgebra.ext <;> simp [cmConjugate]

def cmConjugateHom : CMOrder31 →+* CMOrder31 where
  toFun := cmConjugate
  map_zero' := by
    apply QuadraticAlgebra.ext <;> simp [cmConjugate]
  map_one' := by
    apply QuadraticAlgebra.ext <;>
      simp only [cmConjugate, QuadraticAlgebra.re_one,
        QuadraticAlgebra.im_one, add_zero, neg_zero]
  map_add' x y := by
    apply QuadraticAlgebra.ext <;> simp [cmConjugate] <;> ring
  map_mul' x y := by
    apply QuadraticAlgebra.ext <;>
      simp only [cmConjugate, QuadraticAlgebra.re_mul,
        QuadraticAlgebra.im_mul] <;> ring

def cmNorm (x:CMOrder31) : ℤ :=
  x.re^2+x.re*x.im+8*x.im^2

theorem cmNorm_from_conjugation (x:CMOrder31) :
    x*cmConjugate x = (cmNorm x:CMOrder31) := by
  apply QuadraticAlgebra.ext
  · change x.re*(x.re+x.im) + (-8)*x.im*(-x.im) = cmNorm x
    dsimp [cmNorm]
    ring
  · change x.re*(-x.im)+x.im*(x.re+x.im)+1*x.im*(-x.im)=0
    ring

theorem cmNorm_mul (x y:CMOrder31) :
    cmNorm (x*y) = cmNorm x * cmNorm y := by
  simp only [cmNorm,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
  ring

theorem cmNorm_square (x:CMOrder31) :
    4*cmNorm x = (2*x.re+x.im)^2+31*x.im^2 := by
  simp [cmNorm]
  ring

theorem cmNorm_nonnegative (x:CMOrder31) :
    0 ≤ cmNorm x := by
  have hh := cmNorm_square x
  nlinarith [sq_nonneg (2*x.re+x.im), sq_nonneg x.im]

theorem cmNorm_not_two (x:CMOrder31) :
    cmNorm x ≠ 2 := by
  intro hx
  have hh := cmNorm_square x
  have hsq : (2*x.re+x.im)^2+31*x.im^2=8 := by
    omega
  have him : x.im = 0 := by
    by_contra hne
    have hl : x.im ≤ -1 ∨ 1 ≤ x.im := by omega
    rcases hl with hneg|hpos
    · nlinarith [sq_nonneg (2*x.re+x.im)]
    · nlinarith [sq_nonneg (2*x.re+x.im)]
  have hre : x.re^2 = 2 := by
    simp [cmNorm,him] at hx
    nlinarith
  have hlo : -1 ≤ x.re := by nlinarith
  have hhi : x.re ≤ 1 := by nlinarith
  interval_cases x.re <;> norm_num at hre

def cmOmega : CMOrder31 := ⟨0,1⟩

theorem cmOmega_norm_eight : cmNorm cmOmega = 8 := by
  norm_num [cmOmega,cmNorm]

theorem cmConj_sends_plus_to_minus (x:CMOrder31) :
    cmPlusHom (cmConjugate x) = cmMinusHom x := by
  simp only [cmPlusHom_apply,cmMinusHom_apply,cmConjugate]
  have hroot := cm_roots_add
  push_cast
  linear_combination - (x.im:ConductorResidues)*hroot

theorem cmConj_sends_minus_to_plus (x:CMOrder31) :
    cmMinusHom (cmConjugate x) = cmPlusHom x := by
  simp only [cmPlusHom_apply,cmMinusHom_apply,cmConjugate]
  have hroot := cm_roots_add
  push_cast
  linear_combination - (x.im:ConductorResidues)*hroot

#print axioms cmConjugate_involutive
#print axioms cmConjugateHom
#print axioms cmNorm_from_conjugation
#print axioms cmNorm_mul
#print axioms cmNorm_nonnegative
#print axioms cmNorm_not_two
#print axioms cmOmega_norm_eight
#print axioms cmConj_sends_plus_to_minus
#print axioms cmConj_sends_minus_to_plus
end GPT6GZKFullStrike
