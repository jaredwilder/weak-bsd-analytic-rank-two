import OneFieldAllBounds
/-! Genuine unconditional infinite SET OF DISTINCT NATURAL RATIONAL
PRIMES p in the ONE fixed actual E2605 Kummer affine Galois field,
carrying ONE chosen order-six Frobenius automorphism (up to inversion).
Not merely arbitrarily large varying fields or classes. -/
namespace CrossCloseFixedField
open GPT62Morning CrossCloseHardParity CrossCloseCM3 GPT62GeneralFrob
open CrossCloseKummerFp CrossCloseSah CrossCloseKrull
open groupCohomology NumberField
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

theorem actual_E2605_one_field_infinitely_many_distinct_rational_primes :
    ∃ (P R:RP71) (Q W:AQ71)
      (hQ:3 • Q=actualRationalPoint P)
      (hW:3 • W=actualRationalPoint R),
        let c:=trueCanonical P Q hQ
        let d:=trueCanonical R W hW
        ∃ (g:(K71AffineField c d) ≃ₐ[ℚ] (K71AffineField c d))
          (hg:orderOf g=6),
          Set.Infinite {p:ℕ | p.Prime ∧
            ∃ (I:Ideal (NumberField.RingOfIntegers (K71AffineField c d))),
              I.IsPrime ∧ I.under ℤ=Ideal.span {(p:ℤ)} ∧
              (IsArithFrobAt ℤ g I ∨ IsArithFrobAt ℤ g⁻¹ I)} := by
  obtain ⟨P,R,Q,W,hQ,hW,g,hg,hB⟩ :=
    actual_E2605_one_fixed_field_all_bounds
  refine ⟨P,R,Q,W,hQ,hW,g,hg,?_⟩
  intro hfin
  obtain ⟨M,hM⟩:=hfin.exists_le
  obtain ⟨p,I,hprime,hgt,hI,hunder,hfrob⟩:=hB M
  have hpMem : p ∈ {p:ℕ | p.Prime ∧
        ∃ I:Ideal (NumberField.RingOfIntegers
          (K71AffineField (trueCanonical P Q hQ) (trueCanonical R W hW))),
         I.IsPrime ∧ I.under ℤ=Ideal.span {(p:ℤ)} ∧
         (IsArithFrobAt ℤ g I ∨ IsArithFrobAt ℤ g⁻¹ I)} :=
    ⟨hprime,I,hI,hunder,hfrob⟩
  exact Nat.not_le_of_lt hgt (hM p hpMem)

#print axioms actual_E2605_one_field_infinitely_many_distinct_rational_primes
end
end CrossCloseFixedField
