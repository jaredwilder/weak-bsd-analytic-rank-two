import ClassThreeOrbit
import PeerCMFusion
import HeegnerFormsToCMIdeals31
import Mathlib
/-!
Cross-domain Heegner class dictionary: actual ideals associated to
three explicitly reduced primitive quadratic forms with D=-31:
 (1,1,8)↔unit O,
 (2,-1,4)↔P=(2,ω),
 (2,1,4)↔Q=(2,ω-1),
whose REAL abstract class-group images are [1], [P], [P]^2.

This works directly with the peer's genuine reduced-form list and
same actual CM order. It is an exact class representative dictionary,
NOT yet a formal proof of universal Gauss form↔ideal class equivalence
or the Heegner trace / modular-parameterization correspondence.
-/
namespace GPT6CMClass31
open GPT6GZKFullStrike
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

/-- The arithmetic ideal attached to a positive integral primitive
binary quadratic form [A,B,C] of discriminant -31 (odd B):
(A, (-B+√(-31))/2) = (A, ω-(B+1)/2).
The index C is constrained by B²−4AC=-31, but need not appear in the
literal ideal formula. We do not assume any global form-class↔ideal
class equivalence theorem in this definition. -/
def idealFromForm (A:ℕ) (B:ℤ) : Ideal CMOrder31 :=
  Ideal.span {((A:ℕ):CMOrder31),cmOmega-((((B+1)/2:ℤ)):CMOrder31)}

def reducedFormPrincipalIdeal : Ideal CMOrder31 := Ideal.span {(1:CMOrder31),cmOmega}
def reducedFormPrimeIdeal : Ideal CMOrder31 := Ideal.span {(2:CMOrder31),cmOmega}
def reducedFormConjugateIdeal : Ideal CMOrder31 := Ideal.span {(2:CMOrder31),cmOmega-1}

/-- The exact three classical reduced forms of discriminant -31
map via the standard literal arithmetic ideal formula to our three
independently proved ideal generators. -/
theorem reducedForm_118_exact_ideal :
  idealFromForm 1 1 = Ideal.span {(1:CMOrder31),cmOmega-1} := by
  norm_num [idealFromForm]

theorem reducedForm_2neg14_exact_ideal :
  idealFromForm 2 (-1) = reducedFormPrimeIdeal := by
  simp [idealFromForm,reducedFormPrimeIdeal]

theorem reducedForm_214_exact_ideal :
  idealFromForm 2 1 = reducedFormConjugateIdeal := by
  norm_num [idealFromForm,reducedFormConjugateIdeal]

theorem reducedFormPrincipalIdeal_top : reducedFormPrincipalIdeal = ⊤ := by
  apply (Ideal.eq_top_iff_one _).mpr
  exact Ideal.subset_span (by simp [reducedFormPrincipalIdeal])

theorem reducedFormPrimeIdeal_matches_P :
  reducedFormPrimeIdeal = primeTwoIdeal :=
  peer_generator_ideal_eq_our_kernel_prime

theorem reducedFormConjugateIdeal_matches_Q :
  reducedFormConjugateIdeal = conjugatePrimeTwoIdeal := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with h2 | hω
    · subst z
      change evalMod2One (2:CMOrder31)=0
      decide
    · subst z
      change evalMod2One (cmOmega-1)=0
      decide
  · intro z hz
    have hzv : evalMod2One z=0 := (RingHom.mem_ker).mp hz
    have hmod : (((z.re+z.im:ℤ)):ZMod 2)=0 := hzv
    obtain ⟨k,hk⟩ :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (z.re+z.im) 2).mp hmod
    have heq : z = (k:CMOrder31)*2 + ((z.im:ℤ):CMOrder31)*(cmOmega-1) := by
      apply QuadraticAlgebra.ext
      · simp only [QuadraticAlgebra.re_add,QuadraticAlgebra.re_mul,
          QuadraticAlgebra.re_intCast,QuadraticAlgebra.im_intCast,
          QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub]
        norm_num [cmOmega,QuadraticAlgebra.re_ofNat,
          QuadraticAlgebra.im_ofNat,QuadraticAlgebra.re_one,
          QuadraticAlgebra.im_one] at *
        omega
      · simp only [QuadraticAlgebra.im_add,QuadraticAlgebra.im_mul,
          QuadraticAlgebra.re_intCast,QuadraticAlgebra.im_intCast,
          QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub]
        norm_num [cmOmega,QuadraticAlgebra.re_ofNat,
          QuadraticAlgebra.im_ofNat,QuadraticAlgebra.re_one,
          QuadraticAlgebra.im_one]
    rw [heq]
    apply reducedFormConjugateIdeal.add_mem
    · exact reducedFormConjugateIdeal.mul_mem_left k
        (Ideal.subset_span (by simp [reducedFormConjugateIdeal]))
    · exact reducedFormConjugateIdeal.mul_mem_left (z.im:ℤ)
        (Ideal.subset_span (by simp [reducedFormConjugateIdeal]))

/-- The reduced form (1,1,8) maps to the UNIT ideal,
by its explicit primitive quadratic form-to-ideal formula. -/
theorem reducedForm_118_unit_class : idealFromForm 1 1 = ⊤ := by
  rw [reducedForm_118_exact_ideal]
  apply (Ideal.eq_top_iff_one _).mpr
  exact Ideal.subset_span (by simp)

/-- The exactly three named discriminant-(-31) reduced forms map to the
unit, P, and Q ideals of the *same* CM quadratic order, respectively.
Our group theory verifies that their images inside the real ClassGroup
are the classes [1], [P], and [P]^2. This does not claim that ALL ideals
are represented by these forms absent a formal Gauss reduction theorem. -/
theorem reducedCM31_form_ideal_dictionary :
  idealFromForm 1 1 = ⊤ ∧
  idealFromForm 2 (-1) = primeTwoIdeal ∧
  idealFromForm 2 1 = conjugatePrimeTwoIdeal ∧
  conjugateClass3 = primeClass3^2 ∧
  orderOf primeClass3 = 3 := by
  exact ⟨reducedForm_118_unit_class,
    reducedForm_2neg14_exact_ideal.trans reducedFormPrimeIdeal_matches_P,
    reducedForm_214_exact_ideal.trans reducedFormConjugateIdeal_matches_Q,
    conjugateClass3_eq_square,primeClass3_order_eq_three⟩

/-- The actual THREE named reduced forms are represented by the
unit ideal, P, and conjugate P, with explicit order-three classes.
This is the exact arithmetic class structure for the peer Heegner
reduced-form list, without claiming a completed modular trace. -/
theorem reducedForms_three_explicit_ideal_classes :
  reducedFormPrincipalIdeal = ⊤ ∧
  reducedFormPrimeIdeal = primeTwoIdeal ∧
  reducedFormConjugateIdeal = conjugatePrimeTwoIdeal ∧
  conjugateClass3 = primeClass3^2 ∧
  orderOf primeClass3 = 3 := by
  exact ⟨reducedFormPrincipalIdeal_top,
    reducedFormPrimeIdeal_matches_P,
    reducedFormConjugateIdeal_matches_Q,
    conjugateClass3_eq_square,primeClass3_order_eq_three⟩

#print axioms reducedForm_118_exact_ideal
#print axioms reducedForm_2neg14_exact_ideal
#print axioms reducedForm_214_exact_ideal
#print axioms reducedFormPrincipalIdeal_top
#print axioms reducedFormPrimeIdeal_matches_P
#print axioms reducedFormConjugateIdeal_matches_Q
#print axioms reducedCM31_form_ideal_dictionary
#print axioms reducedForms_three_explicit_ideal_classes
end GPT6CMClass31
