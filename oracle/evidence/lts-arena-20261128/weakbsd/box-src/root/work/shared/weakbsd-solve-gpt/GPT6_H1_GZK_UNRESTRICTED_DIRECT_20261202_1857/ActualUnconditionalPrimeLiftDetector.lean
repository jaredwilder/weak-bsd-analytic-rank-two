import ActualAffinePrimeLiftFixedField
import E2605UnconditionalKummerPrimeDetector
/-! True original E2605 rational Kummer seed, actual finite Galois
field and real arithmetic Frobenius witnesses: every absolute-Galois
lift of the same selected arithmetic Frobenius has 1/0 evaluations
of the TWO genuinely independent rational 3-Kummer cocycles.
No chosen lift ambiguity, no abstract field or postulated prime.
Still needs local Tate reciprocity to turn the Frobenius evaluation
into genuine Selmer localizations; no H1/weakBSD claim. -/
namespace GPT6HardGZKEigenspace
open GPT62Morning GPT62GeneralFrob GPT6HardDescent CrossCloseHardParity
open CrossCloseKrull CrossCloseSah groupCohomology NumberField
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
local instance : Fact (∀ r:ℚ,r^2 ≠ (-71:ℚ)+0*r) := ⟨fun r h => by nlinarith [sq_nonneg r]⟩
local instance (priority := 2000) : Algebra K71 L71 := AlgebraicClosure.instAlgebra K71
local instance : Algebra.IsAlgebraic ℚ L71 := Algebra.IsAlgebraic.trans ℚ K71 L71
local instance : IsAlgClosure ℚ L71 := ⟨inferInstance,inferInstance⟩
local instance : IsGalois ℚ L71 := IsAlgClosure.isGalois _ _
local instance : IsGalois K71 L71 := IsAlgClosure.isGalois _ _
local instance : DecidableEq K71 := Classical.decEq _
local instance : DecidableEq L71 := Classical.decEq _
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Actual selected E2605 Kummer seed 1 and test 0 are preserved
under EVERY rational absolute-Galois lift k with k|finiteField = σ.
All assumptions here are genuine data selected in peer; final next
theorem removes their existential status completely. -/
theorem true_E2605_selected_prime_all_lifts_detect
 (P R:RP71) (Q W:AQ71)
 (hQ:3 • Q=actualRationalPoint P)
 (hW:3 • W=actualRationalPoint R)
 (l:VQ71→ₗ[ZMod 3] ZMod 3) (g:GQ71) (hg2:g^2∈H71)
 (σ:(K71AffineField (trueCanonical P Q hQ) (trueCanonical R W hW)) ≃ₐ[ℚ]
     (K71AffineField (trueCanonical P Q hQ) (trueCanonical R W hW)))
 (hker:(⟨g^2,hg2⟩:H71) ∈ actionKernel H71 VQ71)
 (hseed:l (evalFun (trueCanonical P Q hQ) (⟨g^2,hg2⟩:H71))=1)
 (htest:l (evalFun (trueCanonical R W hW) (⟨g^2,hg2⟩:H71))=0)
 (hrestrict:∀x:K71AffineField (trueCanonical P Q hQ) (trueCanonical R W hW),
    ((σ x : K71AffineField (trueCanonical P Q hQ) (trueCanonical R W hW)):L71)=g (x:L71))
 (k:GQ71)
 (hkrestrict:∀ x:K71AffineField (trueCanonical P Q hQ) (trueCanonical R W hW),
      k (x:L71) = ((σ x:K71AffineField (trueCanonical P Q hQ) (trueCanonical R W hW)):L71)) :
  ∃ (hk2:k^2∈H71),
   (⟨k^2,hk2⟩:H71)∈actionKernel H71 VQ71 ∧
   l (evalFun (trueCanonical P Q hQ) ⟨k^2,hk2⟩)=1 ∧
   l (evalFun (trueCanonical R W hW) ⟨k^2,hk2⟩)=0 := by
  have hcc : LocallyConstantMap H71 VQ71 (evalFun (trueCanonical P Q hQ)) :=
    trueCanonical_continuous P Q hQ
  have hdd : LocallyConstantMap H71 VQ71 (evalFun (trueCanonical R W hW)) :=
    trueCanonical_continuous R W hW
  have heq : ∀ x:K71AffineField (trueCanonical P Q hQ) (trueCanonical R W hW),
      k (x:L71)=g (x:L71) := by
    intro x
    rw [hkrestrict x,hrestrict x]
  obtain ⟨hk2,hker2,hc,hd⟩ := true_E2605_actual_arithmetic_Frobenius_all_lifts_square_evals
    (trueCanonical P Q hQ) (trueCanonical R W hW) hcc hdd g k hg2 hker heq
  refine ⟨hk2,hker2,?_,?_⟩
  · rw [hc]; exact hseed
  · rw [hd]; exact htest

/-- UNCONDITIONAL E2605 witness for one actual finite Galois
number field and infinitely many rational primes, plus full
representative-independent squared 3-Kummer seed and test detection.
There are no user-assumed cohomology, parity, prime or field inputs.
This does not assert that every arithmetic prime lifts into the selected
absolute Galois generator; the existential arithmetic prime itself is
real and independently selected in the peer. -/
theorem true_E2605_unconditional_arithmetic_prime_all_absolute_lifts_seed_test :
  ∃ (P R:RP71) (Q W:AQ71)
    (hQ:3 • Q=actualRationalPoint P)
    (hW:3 • W=actualRationalPoint R),
    let c:=trueCanonical P Q hQ
    let d:=trueCanonical R W hW
    ∃ (l:VQ71→ₗ[ZMod 3] ZMod 3) (g:GQ71) (hg2:g^2∈H71)
      (σ:(K71AffineField c d) ≃ₐ[ℚ] (K71AffineField c d)),
       orderOf σ=6 ∧
       (∀ B:ℕ, ∃ (p:ℕ) (I:Ideal (NumberField.RingOfIntegers (K71AffineField c d))),
           p.Prime ∧ B<p ∧ I.IsPrime ∧
           I.under ℤ=Ideal.span {(p:ℤ)} ∧
           (IsArithFrobAt ℤ σ I ∨ IsArithFrobAt ℤ σ⁻¹ I)) ∧
       (∀ k:GQ71,
          (∀ x:K71AffineField c d,
             k (x:L71)=((σ x:K71AffineField c d):L71)) →
            ∃ (hk2:k^2∈H71),
              (⟨k^2,hk2⟩:H71)∈actionKernel H71 VQ71 ∧
              l (evalFun c ⟨k^2,hk2⟩)=1 ∧
              l (evalFun d ⟨k^2,hk2⟩)=0) := by
  obtain ⟨P,R,Q,W,hQ,hW,l,g,hg2,σ,hout,hker,hseed,htest,hrestrict,horder,hprimes⟩ :=
    GPT6HardDescent.actual_E2605_unconditional_rational_prime_Kummer_SEED_TEST
  refine ⟨P,R,Q,W,hQ,hW,l,g,hg2,σ,horder,hprimes,?_⟩
  intro k hk
  exact true_E2605_selected_prime_all_lifts_detect P R Q W hQ hW
      l g hg2 σ hker hseed htest hrestrict k hk

#print axioms true_E2605_selected_prime_all_lifts_detect
#print axioms true_E2605_unconditional_arithmetic_prime_all_absolute_lifts_seed_test
end
end GPT6HardGZKEigenspace
