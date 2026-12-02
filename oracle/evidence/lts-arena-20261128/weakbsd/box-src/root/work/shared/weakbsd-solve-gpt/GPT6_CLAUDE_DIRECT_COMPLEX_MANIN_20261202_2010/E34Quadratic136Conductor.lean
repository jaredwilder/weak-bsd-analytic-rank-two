import E34ActualPrimitive136
import Mathlib
/-! True primitive conductor-136 quadratic character of Q(sqrt34),
proving NO lower Dirichlet-character level via explicit actual
units with χ136=-1 that reduce to 1 in every proper divisor. -/
namespace E34ComplexPeriod
open E34ManinCertificate
set_option maxHeartbeats 150000000
set_option maxRecDepth 20000
noncomputable section

private theorem factor_forces_one (d:ℕ)
 (h:DirichletCharacter.FactorsThrough actualQuadraticCharacter136 d)
 (u:ℤ) (hc:IsCoprime u 136) (heq:(u:ZMod d)=1) :
  actualQuadraticCharacter136 (u:ZMod 136)=1 := by
  obtain ⟨hd,χ,hχ⟩:=h
  have hh : actualQuadraticCharacter136 (u:ZMod 136)=χ (u:ZMod d) := by
    rw [hχ]
    exact DirichletCharacter.changeLevel_eq_cast_of_dvd' χ hd hc
  simpa only [heq,map_one] using hh

private def chiWitness : ℕ → ℤ
  | 1 => 7
  | 2 => 7
  | 4 => 13
  | 8 => 41
  | 17 => 35
  | 34 => 35
  | 68 => 69
  | _ => 7

private theorem chiWitness_finite_divisor_cases (d:ℕ)
 (hd:d∣136) (hproper:d≠136) :
  d=1∨d=2∨d=4∨d=8∨d=17∨d=34∨d=68 := by
  have hl : d∈ Nat.divisors 136 := Nat.mem_divisors.mpr ⟨hd,by norm_num⟩
  have heq : Nat.divisors 136 = ({1,2,4,8,17,34,68,136}:Finset ℕ) := by
    decide +kernel
  rw [heq] at hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  omega

private theorem charNegAt (u:ℤ)
 (h:quadraticCharacter136 ((u:ZMod 136).val)=-1) :
  actualQuadraticCharacter136 (u:ZMod 136)= -1 := by
  rw [actualQuadraticCharacter136_correct]
  exact_mod_cast h

private theorem chiWitness_ok (d:ℕ) (hd:d∣136) (hproper:d≠136) :
 IsCoprime (chiWitness d) 136 ∧
 ((chiWitness d:ℤ):ZMod d)=1 ∧
 actualQuadraticCharacter136 ((chiWitness d:ℤ):ZMod 136)= -1 := by
  have hcase := chiWitness_finite_divisor_cases d hd hproper
  rcases hcase with h|h|h|h|h|h|h
  all_goals
    subst d
    constructor
    · decide +kernel
    constructor
    · decide +kernel
    · apply charNegAt
      decide +kernel

theorem actualQuadraticCharacter136_primitive :
  DirichletCharacter.IsPrimitive actualQuadraticCharacter136 := by
  have hdiv := DirichletCharacter.conductor_dvd_level actualQuadraticCharacter136
  have hcases :
     (DirichletCharacter.conductor actualQuadraticCharacter136)=136 ∨
     (DirichletCharacter.conductor actualQuadraticCharacter136)≠136 := by
    exact eq_or_ne _ _
  rcases hcases with heq|hne
  · exact heq
  · have ⟨hcop,hmod,hneg⟩ :=
      chiWitness_ok (DirichletCharacter.conductor actualQuadraticCharacter136)
        hdiv hne
    have hfact := DirichletCharacter.factorsThrough_conductor actualQuadraticCharacter136
    have hpos := factor_forces_one _ hfact _ hcop hmod
    exact (by have hc : (-1:ℂ)=1 := hneg.symm.trans hpos
              norm_num at hc)

#print axioms factor_forces_one
#print axioms chiWitness_ok
#print axioms actualQuadraticCharacter136_primitive
end
end E34ComplexPeriod
