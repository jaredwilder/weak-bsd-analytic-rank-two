import ActualE2605CanonicalIndependent
/-! Unconditional infinite arbitrary-large RATIONAL prime selection:
actual E2605 rational rank-three -> independent actual canonical
Kummer classes -> actual conjugation + parity -> actual order-six
arithmetic Frobenius in a finite Galois field with true integer ideals.
NO assumed cohomology class independence, eigenfunctional, parity,
continuity, prime existence, or Chebotarev assumption. This does NOT
claim derivative H1=0, Kolyvagin/Gross-Zagier, or BSD. -/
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

theorem actual_E2605_unconditional_order_six_rational_prime (B:ℕ) :
    ∃ (P R:RP71) (Q W:AQ71)
      (hQ:3 • Q=actualRationalPoint P)
      (hW:3 • W=actualRationalPoint R),
        let c:=trueCanonical P Q hQ
        let d:=trueCanonical R W hW
        ∃ (g:(K71AffineField c d) ≃ₐ[ℚ] (K71AffineField c d))
          (hg:orderOf g=6) (p:ℕ)
          (I:Ideal (NumberField.RingOfIntegers (K71AffineField c d))),
          p.Prime ∧ B<p ∧ I.IsPrime ∧
          I.under ℤ=Ideal.span {(p:ℤ)} ∧
          (IsArithFrobAt ℤ g I ∨ IsArithFrobAt ℤ g⁻¹ I) := by
  obtain ⟨P,R,Q,W,hQ,hW,hclasses,hnonzero⟩ :=
    actual_E2605_two_independent_canonical_H71_classes
  exact ⟨P,R,Q,W,hQ,hW,
    actual_E2605_nat_primes_no_parity_no_eigen_assumptions
      P R Q W hQ hW hclasses hnonzero B⟩

#print axioms actual_E2605_unconditional_order_six_rational_prime
end
end CrossCloseCM3
