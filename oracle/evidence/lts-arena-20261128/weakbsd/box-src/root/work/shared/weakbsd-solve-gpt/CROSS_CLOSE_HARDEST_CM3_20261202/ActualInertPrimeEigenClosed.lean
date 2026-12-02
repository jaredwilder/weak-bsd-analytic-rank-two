import ActualE2605ConjugationNonscalar
import ActualInertPrimeParityBridge
/-! Remove remaining conjugation-eigenfunctional hypothesis from
genuine E2605 rational order-six arithmetic prime theorem. The true
Galois -I obstruction is now PROVED. Only independence of actual
canonical rational Kummer classes remains in this theorem statement. -/
namespace CrossCloseCM3
open GPT62Morning CrossCloseHardParity GPT62GeneralFrob
open CrossCloseKummerFp CrossCloseSah groupCohomology NumberField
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

theorem actual_E2605_nat_primes_no_parity_no_eigen_assumptions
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
      (hg:orderOf g=6) (p:ℕ)
      (I:Ideal (NumberField.RingOfIntegers (K71AffineField c d))),
       p.Prime ∧ B<p ∧ I.IsPrime ∧
       I.under ℤ=Ideal.span {(p:ℤ)} ∧
       (IsArithFrobAt ℤ g I ∨ IsArithFrobAt ℤ g⁻¹ I) :=
  actual_E2605_K71_order_six_rational_prime_from_two_classes
    P R Q W hQ hW hClasses hNonzero
    actual_E2605_complex_conjugation_not_scalar_minus_one B

#print axioms actual_E2605_nat_primes_no_parity_no_eigen_assumptions
end
end CrossCloseCM3
