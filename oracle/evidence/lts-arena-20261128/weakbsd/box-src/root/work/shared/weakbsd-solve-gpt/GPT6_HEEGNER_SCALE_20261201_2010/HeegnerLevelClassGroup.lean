import HeegnerThreeScalings
import Mathlib
/-!
Full genuine abstract ClassGroup mapping, not merely scaled Z-lattice:
all THREE conductor-level Heegner ideals are proved invertible and their
classes are exactly the three group elements 1, [Q], [P] in O_-31.
This closes the missing bridge between peer huge conductor binary forms
and the ACTUAL 3-torsion group, without assuming global Gauss theory.
-/
namespace GPT6CMHeegnerScale
open GPT6GZKFullStrike GPT6CMClass31
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

/-- General transfer lemma: two integral ideals related by nonzero
principal factors have the SAME genuine ClassGroup class, with an
explicit proof of invertibility of the first if the second is a unit
fractional ideal. No Dedekind or binary-form ideal correspondence. -/
theorem scaled_ideal_isUnit
  (J I:Ideal O) (k a:O) (ha:a≠0)
  (hI:IsUnit (I:CMFracIdeal))
  (h:J*Ideal.span {k}=Ideal.span {a}*I) :
  IsUnit (J:CMFracIdeal) := by
  apply isUnit_of_mul_isUnit_left (y:=((Ideal.span {k}:Ideal O):CMFracIdeal))
  have heq : (J:CMFracIdeal) * ((Ideal.span {k}:Ideal O):CMFracIdeal) =
      ((Ideal.span {a}:Ideal O):CMFracIdeal) * (I:CMFracIdeal) := by
    rw [← FractionalIdeal.coeIdeal_mul,← FractionalIdeal.coeIdeal_mul]
    exact congrArg (fun V:Ideal O => (V:CMFracIdeal)) h
  rw [heq]
  exact (by
    apply IsUnit.mul
    · apply isUnit_iff_exists_inv.mpr
      exact ⟨(((Ideal.span {a}:Ideal O):CMFracIdeal))⁻¹,
        FractionalIdeal.coe_ideal_span_singleton_mul_inv CMFrac ha⟩
    · exact hI)

theorem scaled_ideal_same_class
  (J I:Ideal O) (k a:O) (hk:k≠0) (ha:a≠0)
  (hJ:IsUnit (J:CMFracIdeal))
  (hI:IsUnit (I:CMFracIdeal))
  (h:J*Ideal.span {k}=Ideal.span {a}*I) :
  ClassGroup.mk CMFrac hJ.unit = ClassGroup.mk CMFrac hI.unit := by
  have hJ' : (hJ.unit:CMFracIdeal) = (J:CMFracIdeal) := rfl
  have hI' : (hI.unit:CMFracIdeal) = (I:CMFracIdeal) := rfl
  apply (ClassGroup.mk_eq_mk_of_coe_ideal hJ' hI').mpr
  refine ⟨k,a,hk,ha,?_⟩
  rwa [mul_comm (Ideal.span {k}) J]

private theorem hA0 : (217152800:O)≠0 := by decide
private theorem hA1 : (1520069600:O)≠0 := by decide
private theorem hk0 : scale0≠0 := by decide
private theorem hk1 : scale1≠0 := by decide
private theorem hk2 : scale2≠0 := by decide

private theorem reduced0_isUnit :
    IsUnit (((Ideal.span {(1:O),cmOmega}):Ideal O):CMFracIdeal) := by
  have heq : Ideal.span {(1:O),cmOmega} = (⊤:Ideal O) :=
    reducedFormPrincipalIdeal_top
  rw [heq]
  simp

theorem level0Unit : IsUnit (levelIdeal0:CMFracIdeal) :=
  scaled_ideal_isUnit levelIdeal0 (Ideal.span {(1:O),cmOmega}) scale0
    (217152800:O) hA0 reduced0_isUnit levelIdeal0_principal_scaled

theorem level1Unit : IsUnit (levelIdeal1:CMFracIdeal) :=
  scaled_ideal_isUnit levelIdeal1 conjugatePrimeTwoIdeal scale1
    (1520069600:O) hA1 fractional_conjugate_prime_isUnit
    (by
      rw [← reducedFormConjugateIdeal_matches_Q]
      exact levelIdeal1_conjugate_prime_scaled)

theorem level2Unit : IsUnit (levelIdeal2:CMFracIdeal) :=
  scaled_ideal_isUnit levelIdeal2 primeTwoIdeal scale2
    (1520069600:O) hA1 fractional_prime_isUnit
    (by
      rw [← reducedFormPrimeIdeal_matches_P]
      exact levelIdeal2_prime_scaled)

noncomputable def levelClass0 : ClassGroup O :=
  ClassGroup.mk CMFrac level0Unit.unit
noncomputable def levelClass1 : ClassGroup O :=
  ClassGroup.mk CMFrac level1Unit.unit
noncomputable def levelClass2 : ClassGroup O :=
  ClassGroup.mk CMFrac level2Unit.unit

/-- All 3 gigantic level-N Heegner ideals have EXACT genuine class
equalities, no abstract form-to-class correspondence assumed. -/
theorem levelClass0_eq_one : levelClass0=1 := by
  unfold levelClass0
  have h := scaled_ideal_same_class levelIdeal0
      (Ideal.span {(1:O),cmOmega}) scale0 (217152800:O)
      hk0 hA0 level0Unit reduced0_isUnit levelIdeal0_principal_scaled
  rw [h]
  apply (ClassGroup.mk_eq_one_of_coe_ideal (I':=Ideal.span {(1:O),cmOmega}) rfl).mpr
  exact ⟨(1:O),one_ne_zero,by
    exact Ideal.span_pair_eq_span_left_iff_dvd.mpr (one_dvd cmOmega)⟩

theorem levelClass1_eq_conjugate : levelClass1=conjugateClass3 := by
  unfold levelClass1 conjugateClass3
  apply scaled_ideal_same_class levelIdeal1 conjugatePrimeTwoIdeal
      scale1 (1520069600:O) hk1 hA1 level1Unit
      fractional_conjugate_prime_isUnit
  rw [← reducedFormConjugateIdeal_matches_Q]
  exact levelIdeal1_conjugate_prime_scaled

theorem levelClass2_eq_prime : levelClass2=primeClass3 := by
  unfold levelClass2 primeClass3
  apply scaled_ideal_same_class levelIdeal2 primeTwoIdeal
      scale2 (1520069600:O) hk2 hA1 level2Unit
      fractional_prime_isUnit
  rw [← reducedFormPrimeIdeal_matches_P]
  exact levelIdeal2_prime_scaled

theorem actual_conductor_three_classes :
  levelClass0=1 ∧ levelClass1=primeClass3^2 ∧
  levelClass2=primeClass3 ∧ orderOf primeClass3=3 := by
  exact ⟨levelClass0_eq_one,
    levelClass1_eq_conjugate.trans conjugateClass3_eq_square,
    levelClass2_eq_prime,primeClass3_order_eq_three⟩

#print axioms scaled_ideal_isUnit
#print axioms scaled_ideal_same_class
#print axioms levelClass0_eq_one
#print axioms levelClass1_eq_conjugate
#print axioms levelClass2_eq_prime
#print axioms actual_conductor_three_classes
end GPT6CMHeegnerScale
