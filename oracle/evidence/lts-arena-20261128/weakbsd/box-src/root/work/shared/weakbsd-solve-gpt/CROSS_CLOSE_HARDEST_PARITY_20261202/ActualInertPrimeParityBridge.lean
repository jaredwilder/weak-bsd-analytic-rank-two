import ConjugationEigenfunctional
import K71ActualNatPrime
/-! Remove 5 explicit local continuity, cochain parity and eigenfunctional
hypotheses from the REAL E2605 order-six rational prime construction.
True rational-point third-division lifts automatically give continuous
plus-parity Kummer classes. An actual plus-eigenfunctional follows from
the single sharp nonscalar real-structure condition. No fake primes. -/
namespace CrossCloseHardParity
open GPT62Morning GPT62GeneralFrob CrossCloseElliptic CrossCloseKummerFp
open CrossCloseSah CrossCloseKrull groupCohomology
open NumberField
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

def trueCanonical (P:RP71) (Q:AQ71) (hQ:3 • Q=actualRationalPoint P) : CH71 :=
  cocycle 3 Q (actual_rational_lift_fixed P Q hQ)

theorem trueCanonical_continuous (P:RP71) (Q:AQ71)
    (hQ:3 • Q=actualRationalPoint P) :
    LocallyConstantMap H71 VQ71 (evalFun (trueCanonical P Q hQ)) :=
  actual_K71_canonical_Kummer_continuous P Q hQ

theorem trueCanonical_parity (P:RP71) (Q:AQ71)
    (hQ:3 • Q=actualRationalPoint P) :
    ∀ n:H71,n∈actionKernel H71 VQ71 →
      evalFun (trueCanonical P Q hQ)
          (conjElt H71 complexConj71 conj_normalizes_H71 n) =
        complexConj71 • evalFun (trueCanonical P Q hQ) n :=
  actual_rational_Kummer_plus_parity P Q hQ

theorem actual_E2605_K71_order_six_rational_prime_from_two_classes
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
    (hNotNegative:∃v:VQ71,complexConj71 • v≠ -v)
    (B:ℕ) :
    let c:=trueCanonical P Q hQ
    let d:=trueCanonical R W hW
    ∃ (g:(K71AffineField c d) ≃ₐ[ℚ] (K71AffineField c d))
      (hg:orderOf g=6) (p:ℕ) (I:Ideal (NumberField.RingOfIntegers (K71AffineField c d))),
       p.Prime ∧ B<p ∧ I.IsPrime ∧
       I.under ℤ=Ideal.span {(p:ℤ)} ∧
       (IsArithFrobAt ℤ g I ∨ IsArithFrobAt ℤ g⁻¹ I) := by
  let c:=trueCanonical P Q hQ
  let d:=trueCanonical R W hW
  letI : Fact (LocallyConstantMap H71 VQ71 (evalFun c)) :=
    ⟨trueCanonical_continuous P Q hQ⟩
  letI : Fact (LocallyConstantMap H71 VQ71 (evalFun d)) :=
    ⟨trueCanonical_continuous R W hW⟩
  obtain ⟨l,hl,heig⟩ :=
    fixed_eigenfunctional_of_not_negative complexConj71 conj_order_two hNotNegative
  exact actual_K71_nat_prime_frobenius_arbitrarily_large c d hClasses
    hNonzero (1:ZMod 3) (by norm_num)
    (fun n hn => by simpa only [one_smul] using trueCanonical_parity P Q hQ n hn)
    (fun n hn => by simpa only [one_smul] using trueCanonical_parity R W hW n hn)
    l hl (fun v => by simpa only [one_mul] using heig v) B

#print axioms trueCanonical_continuous
#print axioms trueCanonical_parity
#print axioms actual_E2605_K71_order_six_rational_prime_from_two_classes
end
end CrossCloseHardParity
