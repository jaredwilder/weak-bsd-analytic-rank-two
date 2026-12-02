import ActualInertPrimeParityBridge
import ConjEigen
/-! Peer hard-prime theorem had explicit assumption that actual
complex conjugation does NOT act as negative identity on true E2605[3].
This is ALREADY an unconditional kernel result from the peer's
morning ConjEigen. This theorem closes the real-eigenspace/parity
hypothesis of actual order-six prime arithmetic, without inserting
new assumptions. Remaining two rational Kummer classes are explicit. -/
namespace GPT6TrueTwistScale
open GPT62Morning GPT62GeneralFrob CrossCloseElliptic CrossCloseKummerFp
open CrossCloseSah CrossCloseKrull groupCohomology
open NumberField CrossCloseHardParity
noncomputable section
set_option maxHeartbeats 1500000
local instance : Fact (∀ r:ℚ,r^2 ≠ (-71:ℚ)+0*r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩
local instance (priority := 2000) : Algebra K71 L71 := AlgebraicClosure.instAlgebra K71
local instance : Algebra.IsAlgebraic ℚ L71 := Algebra.IsAlgebraic.trans ℚ K71 L71
local instance : IsAlgClosure ℚ L71 := ⟨inferInstance,inferInstance⟩
local instance : IsGalois ℚ L71 := IsAlgClosure.isGalois _ _
local instance : IsGalois K71 L71 := IsAlgClosure.isGalois _ _
local instance : DecidableEq K71 := Classical.decEq _
local instance : DecidableEq L71 := Classical.decEq _
local instance : DecidableEq ℚ := Classical.decEq _
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Genuine original E2605[3] complex conjugation is NOT scalar -1,
by the peer's explicit nonreal division-polynomial-root theorem. -/
theorem true_E2605_complex_conjugation_not_minus_identity :
  ∃ v:VQ71, complexConj71 • v ≠ -v := by
  obtain ⟨v,hvpos,hvneg⟩ := CrossCloseMorning.conj_nonscalar
  exact ⟨v,hvneg⟩

/-- Actual rational prime order-six Frobenius WITHOUT any explicit
parity, continuity, nor eigenfunctional input: all that is discharged
from genuine Kummer points and the actual nonreal 3-division roots.
Explicit still: two independent actual rational mod-3 classes. -/
theorem actual_E2605_K71_order_six_primes_from_independent_rational_classes
    (P R:RP71) (Q W:AQ71)
    (hQ:3 • Q=actualRationalPoint P)
    (hW:3 • W=actualRationalPoint R)
    (hClasses:(H1π (Rep.ofDistribMulAction (ZMod 3) H71 VQ71)).hom
         (trueCanonical P Q hQ) ∉
       Submodule.span (ZMod 3)
         ({(H1π (Rep.ofDistribMulAction (ZMod 3) H71 VQ71)).hom
             (trueCanonical R W hW)}:Set _))
    (hNonzero:(H1π (Rep.ofDistribMulAction (ZMod 3) H71 VQ71)).hom
         (trueCanonical R W hW)≠0)
    (B:ℕ) :
    let c:=trueCanonical P Q hQ
    let d:=trueCanonical R W hW
    ∃ (g:(K71AffineField c d) ≃ₐ[ℚ] (K71AffineField c d))
      (hg:orderOf g=6) (p:ℕ) (I:Ideal (NumberField.RingOfIntegers (K71AffineField c d))),
       p.Prime ∧ B<p ∧ I.IsPrime ∧
       I.under ℤ=Ideal.span {(p:ℤ)} ∧
       (IsArithFrobAt ℤ g I ∨ IsArithFrobAt ℤ g⁻¹ I) :=
  actual_E2605_K71_order_six_rational_prime_from_two_classes P R Q W hQ hW
    hClasses hNonzero true_E2605_complex_conjugation_not_minus_identity B

#print axioms true_E2605_complex_conjugation_not_minus_identity
#print axioms actual_E2605_K71_order_six_primes_from_independent_rational_classes
end
end GPT6TrueTwistScale
