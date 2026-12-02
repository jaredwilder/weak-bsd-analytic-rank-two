import ActualSelectedFrobScalarAllLifts
import FrobeniusInverseDetection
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

/-! Actual inverse arithmetic Frobenius case: the prime realization
yields σ or σ^{-1}, and the Kummer evaluations must retain 1/0
up to the unavoidable negative scalar in the inverse branch. -/
variable (P R:RP71) (Q W:AQ71)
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

include hrestrict
private theorem inverse_restriction_lift
   (x:K71AffineField (trueCanonical P Q hQ) (trueCanonical R W hW)) :
   (((σ⁻¹) x:K71AffineField (trueCanonical P Q hQ) (trueCanonical R W hW)):L71) =
      (g⁻¹) (x:L71) := by
  have he : g (((σ⁻¹) x:K71AffineField (trueCanonical P Q hQ) (trueCanonical R W hW)):L71)=(x:L71) := by
    simpa using (hrestrict ((σ⁻¹) x)).symm
  apply g.injective
  calc
   g (((σ⁻¹) x:K71AffineField (trueCanonical P Q hQ) (trueCanonical R W hW)):L71) = (x:L71) := he
   _ = g ((g⁻¹) (x:L71)) := by simp

/-! Native actual E2605 inverse Frobenius representative and parity. -/
include g hg2 hker hseed htest hrestrict
theorem true_E2605_selected_inverse_prime_all_lifts_detect
 (k:GQ71)
 (hkrestrict:∀ x:K71AffineField (trueCanonical P Q hQ) (trueCanonical R W hW),
      k (x:L71) = (((σ⁻¹) x:K71AffineField (trueCanonical P Q hQ) (trueCanonical R W hW)):L71)) :
  ∃ (hk2:k^2∈H71),
   (⟨k^2,hk2⟩:H71)∈actionKernel H71 VQ71 ∧
   l (evalFun (trueCanonical P Q hQ) ⟨k^2,hk2⟩)= -1 ∧
   l (evalFun (trueCanonical R W hW) ⟨k^2,hk2⟩)=0 := by
  let c:=trueCanonical P Q hQ
  let d:=trueCanonical R W hW
  have hgi : (g⁻¹)^2∈H71 := by simpa only [inv_pow] using H71.inv_mem hg2
  have heq : (⟨(g⁻¹)^2,hgi⟩:H71)=(⟨g^2,hg2⟩:H71)⁻¹ := by
    apply Subtype.ext
    simp only [Subgroup.coe_inv, Subtype.coe_mk,inv_pow]
  have hgkeri : (⟨(g⁻¹)^2,hgi⟩:H71)∈actionKernel H71 VQ71 := by
    rw [heq]
    exact (actionKernel H71 VQ71).inv_mem hker
  have hresti : ∀ x:K71AffineField c d,
      k (x:L71) = (g⁻¹) (x:L71) := by
    intro x
    rw [hkrestrict x,inverse_restriction_lift P R Q W hQ hW g σ hrestrict x]
  have hs : l (evalFun c (⟨(g⁻¹)^2,hgi⟩:H71))= -1 := by
    rw [heq,projected_inv c l (⟨g^2,hg2⟩:H71) hker,hseed]
  have ht : l (evalFun d (⟨(g⁻¹)^2,hgi⟩:H71))=0 := by
    rw [heq,projected_inv d l (⟨g^2,hg2⟩:H71) hker,htest,neg_zero]
  exact true_E2605_selected_prime_all_lifts_detect_scalar P R Q W hQ hW
      l (-1) 0 (g⁻¹) hgi (σ⁻¹) hgkeri hs ht
      (inverse_restriction_lift P R Q W hQ hW g σ hrestrict)
      k hkrestrict

#print axioms true_E2605_selected_inverse_prime_all_lifts_detect
end
end GPT6HardGZKEigenspace
