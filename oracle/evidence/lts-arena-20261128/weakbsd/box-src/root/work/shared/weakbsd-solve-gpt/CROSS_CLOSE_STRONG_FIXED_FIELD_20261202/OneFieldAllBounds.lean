import ActualE2605UnconditionalRationalOrderSix
import K71ActualFiniteOrderSix
import ArbitraryLargeRationalPrimes
/-! Strengthen actual E2605 arbitrary-large rational Frobenius primes:
ONE FINITE GALOIS NUMBER FIELD and ONE order-six AUTOMORPHISM serve
ALL bounds simultaneously. Neither finite field nor g changes with B.
No Chebotarev assumption, no assumed rational Kummer classes. -/
namespace CrossCloseFixedField
open GPT62Morning CrossCloseHardParity CrossCloseCM3 GPT62GeneralFrob
open CrossCloseKummerFp CrossCloseSah CrossCloseKrull groupCohomology NumberField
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
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem actual_E2605_one_fixed_field_all_bounds :
    ∃ (P R:RP71) (Q W:AQ71)
      (hQ:3 • Q=actualRationalPoint P)
      (hW:3 • W=actualRationalPoint R),
        let c:=trueCanonical P Q hQ
        let d:=trueCanonical R W hW
        ∃ (g:(K71AffineField c d) ≃ₐ[ℚ] (K71AffineField c d))
          (hg:orderOf g=6),∀ B:ℕ,
          ∃ (p:ℕ)
            (I:Ideal (NumberField.RingOfIntegers (K71AffineField c d))),
            p.Prime ∧ B<p ∧ I.IsPrime ∧
            I.under ℤ=Ideal.span {(p:ℤ)} ∧
            (IsArithFrobAt ℤ g I ∨ IsArithFrobAt ℤ g⁻¹ I) := by
  obtain ⟨P,R,Q,W,hQ,hW,hclasses,hnonzero⟩ :=
    actual_E2605_two_independent_canonical_H71_classes
  let c:=trueCanonical P Q hQ
  let d:=trueCanonical R W hW
  have hc : LocallyConstantMap H71 VQ71 (evalFun c) :=
    trueCanonical_continuous P Q hQ
  have hd : LocallyConstantMap H71 VQ71 (evalFun d) :=
    trueCanonical_continuous R W hW
  obtain ⟨l,hl,heig⟩ :=
    fixed_eigenfunctional_of_not_negative complexConj71 conj_order_two
      actual_E2605_complex_conjugation_not_scalar_minus_one
  have hpc : ∀ n:H71,n∈actionKernel H71 VQ71 →
      evalFun c (conjElt H71 complexConj71 conj_normalizes_H71 n) =
        (1:ZMod 3) • (complexConj71 • evalFun c n) := by
    intro n hn
    simpa only [one_smul] using trueCanonical_parity P Q hQ n hn
  have hpd : ∀ n:H71,n∈actionKernel H71 VQ71 →
      evalFun d (conjElt H71 complexConj71 conj_normalizes_H71 n) =
        (1:ZMod 3) • (complexConj71 • evalFun d n) := by
    intro n hn
    simpa only [one_smul] using trueCanonical_parity R W hW n hn
  obtain ⟨g,hg⟩ := actual_K71_finite_field_order_six c d
    hclasses hnonzero hc hd (1:ZMod 3) (by norm_num)
    hpc hpd l hl (fun v => by simpa only [one_mul] using heig v)
  letI : FiniteDimensional ℚ (K71AffineField c d) :=
    K71AffineField_finite c d hc hd
  letI : IsGalois ℚ (K71AffineField c d) :=
    K71AffineField_galois c d hc hd
  letI : NumberField (K71AffineField c d) :=
    NumberField.of_module_finite ℚ _
  exact ⟨P,R,Q,W,hQ,hW,g,hg,
    fun B => arbitrarily_large_actual_rational_frobenius_prime
      (K71AffineField c d) g hg B⟩

#print axioms actual_E2605_one_fixed_field_all_bounds
end
end CrossCloseFixedField
