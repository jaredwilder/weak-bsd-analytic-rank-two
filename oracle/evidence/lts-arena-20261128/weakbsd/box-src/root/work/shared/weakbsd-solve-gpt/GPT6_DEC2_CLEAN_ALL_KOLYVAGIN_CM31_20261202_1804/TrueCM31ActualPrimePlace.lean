import TrueCM31NativeNumberfieldReduction
import Mathlib
/-!
Native HeightOneSpectrum prime ideal of the TRUE number field
Q(sqrt(-31)), not a CM-order proxy. All genuine p3 Kolyvagin
primes p≡11 mod372 remain inert: (p) is itself a unique degree-two
prime of the full actual O_K, of exact ideal norm p², and E2605
has actual smooth integral reduction over its residue field.
-/
namespace GPT6CM31TrueMaximalOrderBridge
open IsDedekindDomain
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
local instance : Fact (∀ r:ℚ,r^2 ≠ (-31:ℚ)+0*r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩

private theorem actual_pideal_ne_bot (p:ℕ)(hp:p.Prime) : IK p≠⊥ := by
  intro hbot
  have hm : (p:OK)∈IK p := Ideal.mem_span_singleton_self _
  rw [hbot] at hm
  have hp0 : (p:OK)=0 := hm
  exact (Nat.cast_ne_zero.mpr hp.ne_zero) hp0

/-- Genuine nonzero prime ideal of O_K in the actual HEIGHT ONE
SPECTRUM used by Mathlib NumberField.adicCompletion and LFunction. -/
noncomputable def true_E2605_Kolyvagin_height_one_prime
    (p:ℕ)(hp:p.Prime)(hm:p≡11[MOD372]) :
  IsDedekindDomain.HeightOneSpectrum OK :=
  ⟨IK p,
   (true_CM31_actual_inert_prime_ideal_maximal p hp hm).isPrime,
   actual_pideal_ne_bot p hp⟩

/-- Its actual ideal in O_K is precisely the principal ideal (p). -/
theorem true_E2605_Kolyvagin_height_one_asIdeal
    (p:ℕ)(hp:p.Prime)(hm:p≡11[MOD372]) :
  (true_E2605_Kolyvagin_height_one_prime p hp hm).asIdeal = IK p := rfl

/-- Actual absolute ideal norm in the maximal integer ring of K31,
not an assumed degree-two residue cardinal. -/
theorem true_E2605_Kolyvagin_height_one_ideal_absNorm
    (p:ℕ)(hp:p.Prime)(hm:p≡11[MOD372]) :
  Ideal.absNorm (true_E2605_Kolyvagin_height_one_prime p hp hm).asIdeal = p*p := by
  change Submodule.cardQuot (IK p) = p*p
  rw [Submodule.cardQuot_apply]
  exact true_CM31_actual_ringOfIntegers_residue_card p

/-- THERE IS EXACTLY ONE actual height-one prime above rational p.
Because (p) itself is maximal, any nonzero prime containing p is
that prime. This is the precise number-field inertness fact at all
true p3 Kolyvagin primes, not just a Jacobi-symbol statement. -/
theorem true_CM31_Kolyvagin_prime_unique_above_p
    (p:ℕ)(hp:p.Prime)(hm:p≡11[MOD372])
    (v: IsDedekindDomain.HeightOneSpectrum OK)
    (hv:(p:OK)∈v.asIdeal) :
  v = true_E2605_Kolyvagin_height_one_prime p hp hm := by
  have hle : IK p≤v.asIdeal :=
    (Ideal.span_singleton_le_iff_mem _).mpr hv
  have heq : IK p=v.asIdeal :=
    (true_CM31_actual_inert_prime_ideal_maximal p hp hm).eq_of_le v.isPrime.ne_top hle
  exact IsDedekindDomain.HeightOneSpectrum.ext heq.symm

/-- Unconditional number-field-level Kolyvagin arithmetic:
unique rational-prime place above p, absNorm p² and native E2605
integral good reduction in actual number-field residue quotient.
Global p-adic COMPLETION and L-function coefficient matching remain
separate (neither is assumed here). -/
theorem true_CM31_E2605_inert_places_native_good_reduction
   (p:ℕ)(hp:p.Prime)(hm:p≡11[MOD372]) :
  (∀ v:IsDedekindDomain.HeightOneSpectrum OK,
       (p:OK)∈v.asIdeal →
       v=true_E2605_Kolyvagin_height_one_prime p hp hm) ∧
  Ideal.absNorm (true_E2605_Kolyvagin_height_one_prime p hp hm).asIdeal=p*p ∧
  (E2605_native_numberfield_ideal_reduction p).Δ≠0 := by
  refine ⟨fun v hv => true_CM31_Kolyvagin_prime_unique_above_p p hp hm v hv,
     true_E2605_Kolyvagin_height_one_ideal_absNorm p hp hm,
     true_E2605_native_numberfield_discriminant_nonzero_all_inert p hp hm⟩

#print axioms true_E2605_Kolyvagin_height_one_asIdeal
#print axioms true_E2605_Kolyvagin_height_one_ideal_absNorm
#print axioms true_CM31_Kolyvagin_prime_unique_above_p
#print axioms true_CM31_E2605_inert_places_native_good_reduction
end GPT6CM31TrueMaximalOrderBridge
