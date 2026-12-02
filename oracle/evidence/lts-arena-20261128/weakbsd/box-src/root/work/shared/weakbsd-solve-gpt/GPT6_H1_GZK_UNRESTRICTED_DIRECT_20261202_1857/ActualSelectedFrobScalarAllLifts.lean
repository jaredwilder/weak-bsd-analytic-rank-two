import ActualUnconditionalPrimeLiftDetector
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

/-! General Kummer lift-rigidity over F3 with arbitrary selected scalar values; used for the genuine inverse Frobenius branch. -/
theorem true_E2605_selected_prime_all_lifts_detect_scalar
 (P R:RP71) (Q W:AQ71)
 (hQ:3 • Q=actualRationalPoint P)
 (hW:3 • W=actualRationalPoint R)
 (l:VQ71→ₗ[ZMod 3] ZMod 3) (seed test:ZMod 3) (g:GQ71) (hg2:g^2∈H71)
 (σ:(K71AffineField (trueCanonical P Q hQ) (trueCanonical R W hW)) ≃ₐ[ℚ]
     (K71AffineField (trueCanonical P Q hQ) (trueCanonical R W hW)))
 (hker:(⟨g^2,hg2⟩:H71) ∈ actionKernel H71 VQ71)
 (hseed:l (evalFun (trueCanonical P Q hQ) (⟨g^2,hg2⟩:H71))=seed)
 (htest:l (evalFun (trueCanonical R W hW) (⟨g^2,hg2⟩:H71))=test)
 (hrestrict:∀x:K71AffineField (trueCanonical P Q hQ) (trueCanonical R W hW),
    ((σ x : K71AffineField (trueCanonical P Q hQ) (trueCanonical R W hW)):L71)=g (x:L71))
 (k:GQ71)
 (hkrestrict:∀ x:K71AffineField (trueCanonical P Q hQ) (trueCanonical R W hW),
      k (x:L71) = ((σ x:K71AffineField (trueCanonical P Q hQ) (trueCanonical R W hW)):L71)) :
  ∃ (hk2:k^2∈H71),
   (⟨k^2,hk2⟩:H71)∈actionKernel H71 VQ71 ∧
   l (evalFun (trueCanonical P Q hQ) ⟨k^2,hk2⟩)=seed ∧
   l (evalFun (trueCanonical R W hW) ⟨k^2,hk2⟩)=test := by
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


#print axioms true_E2605_selected_prime_all_lifts_detect_scalar
end
end GPT6HardGZKEigenspace
