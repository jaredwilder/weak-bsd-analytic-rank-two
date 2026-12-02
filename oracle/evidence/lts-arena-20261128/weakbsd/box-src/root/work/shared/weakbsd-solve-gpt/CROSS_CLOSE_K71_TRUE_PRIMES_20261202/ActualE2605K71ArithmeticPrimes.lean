import ActualK71GaloisContinuity
import ActualNinePrimeSelection
/-! Unconditional actual E2605 rational Mordell–Weil Kummer classes
produce infinitely many GENUINE arithmetic Frobenius prime ideals in
a finite number field over K71 with prescribed separating evaluations.
Chebotarev is NOT assumed: certified prime-zeta comparison supplies
the arithmetic primes. This is a true class-level arithmetic
bridge, not the global Gross–Zagier–Kolyvagin descent. -/
namespace CrossClosePair
open CrossCloseMorning CrossCloseKummerFp CrossCloseKrull
open CrossCloseSah CrossCloseOdd GPT62Morning groupCohomology
open MorningKummerClose CrossCloseRestriction CrossCloseNine
open GPT62Cyclic
open scoped Topology
noncomputable section
set_option maxHeartbeats 1500000
local instance : Fact (∀ r:ℚ,r^2 ≠ (-71:ℚ)+0*r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩
local instance (priority := 2000) : Algebra K71 L71 := AlgebraicClosure.instAlgebra K71
local instance : DecidableEq K71 := Classical.decEq _
local instance : DecidableEq L71 := Classical.decEq _
local instance : IsGalois K71 L71 := IsAlgClosure.isGalois _ _
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : FiniteDimensional K71 residualField71 := residualField71_finite
local instance : NumberField residualField71 := residualField71_numberField
local instance : IsGalois residualField71 L71 :=
  IsGalois.tower_top_intermediateField residualField71

def actualResidualPair (c d:C71) (l:T71→ₗ[F] F) :
    (L71≃ₐ[residualField71]L71)→*Pair3 :=
  (projectedPairHom c d l).comp
    (residualGaloisEquiv.toMonoidHom)

theorem actualResidualPair_surjective (c d:C71) (l:T71→ₗ[F] F)
    (hs:Function.Surjective (projectedPairHom c d l)) :
    Function.Surjective (actualResidualPair c d l) :=
  hs.comp residualGaloisEquiv.surjective

theorem actualResidualPair_continuous (c d:C71) (l:T71→ₗ[F] F)
    (hc:Continuous (projectedPairHom c d l:
      residualKernel71→Pair3)) :
    Continuous (actualResidualPair c d l :
      (L71≃ₐ[residualField71]L71)→Pair3) :=
  hc.comp residualGaloisEquiv_continuous

structure ActualPairData where
  c : C71
  d : C71
  l : T71→ₗ[F] F
  class_c_nonzero : (H1π R71).hom c ≠ 0
  class_d_independent : (H1π R71).hom d ∉
    Submodule.span F ({(H1π R71).hom c}:Set (H1 R71))
  l_nonzero : l ≠ 0
  pair_surj : Function.Surjective (projectedPairHom c d l)
  pair_cont : Continuous (projectedPairHom c d l :
    residualKernel71→Pair3)

noncomputable def actualPairData : ActualPairData :=
  Classical.choice (show Nonempty ActualPairData by
    obtain ⟨c,d,hc,hd,l,hl,hs,hcont⟩ :=
      actual_E2605_K71_continuous_surjective_pair
    exact ⟨⟨c,d,l,hc,hd,hl,hs,hcont⟩⟩)

noncomputable def actualE2605Pair : (L71≃ₐ[residualField71]L71)→*Pair3 :=
  actualResidualPair actualPairData.c actualPairData.d actualPairData.l

theorem actualE2605Pair_surj : Function.Surjective actualE2605Pair :=
  actualResidualPair_surjective _ _ _ actualPairData.pair_surj

theorem actualE2605Pair_cont : Continuous
    (actualE2605Pair:(L71≃ₐ[residualField71]L71)→Pair3) :=
  actualResidualPair_continuous _ _ _ actualPairData.pair_cont

def actualNineField : IntermediateField residualField71 L71 :=
  quotientField actualE2605Pair

local instance : FiniteDimensional residualField71 actualNineField :=
  quotientField_finite actualE2605Pair actualE2605Pair_cont
local instance : NumberField actualNineField :=
  NumberField.of_module_finite residualField71 actualNineField
local instance : IsGalois residualField71 actualNineField :=
  quotientField_galois actualE2605Pair

noncomputable def actualNineLine : Subgroup
    (actualNineField ≃ₐ[residualField71] actualNineField) :=
  firstNineLine actualE2605Pair actualE2605Pair_cont actualE2605Pair_surj

/-- An ACTUAL unconditional number field whose infinite arithmetic
prime set distinguishes true rational E2605 rank-three Kummer
cocycles by one vanishing and another nonvanishing mod-three scalar.
Every number field, two cocycles, normal subgroup, prime, and Frobenius
in this theorem comes from genuine elliptic/Galois arithmetic. -/
theorem actual_E2605_K71_infinite_arithmetic_separation :
    ¬ (CrossCloseCubic.selectedNormalThreePrime
         residualField71 actualNineField actualNineLine).Finite :=
  (infinitely_primes_separate_continuous_pair actualE2605Pair
      actualE2605Pair_cont actualE2605Pair_surj).1

/-- The selected Frobenius has first projected character 0 and
second nonzero in the true finite Galois quotient, for every prime
of the infinite prime set. -/
theorem actual_E2605_K71_arithmetic_prime_evaluations
    (q : P (CrossCloseCubic.normalThreeField
      residualField71 actualNineField actualNineLine))
    (hq:q∈CrossCloseCubic.selectedNormalThreePrime
      residualField71 actualNineField actualNineLine) :
    ∃ (Q:P actualNineField)
      (g:actualNineField≃ₐ[residualField71]actualNineField),
      Q.asIdeal.under (NumberField.RingOfIntegers residualField71)=
        (BSDDegreeOne.below residualField71
          (CrossCloseCubic.normalThreeField residualField71 actualNineField actualNineLine) q).asIdeal ∧
      IsArithFrobAt (NumberField.RingOfIntegers residualField71) g Q.asIdeal ∧
      firstCharacter (galNineEquiv actualE2605Pair
        actualE2605Pair_cont actualE2605Pair_surj g)=1 ∧
      secondCharacter (galNineEquiv actualE2605Pair
        actualE2605Pair_cont actualE2605Pair_surj g)≠1 := by
  exact (infinitely_primes_separate_continuous_pair actualE2605Pair
      actualE2605Pair_cont actualE2605Pair_surj).2 q hq

#print axioms actualResidualPair_surjective
#print axioms actualResidualPair_continuous
#print axioms actualE2605Pair_surj
#print axioms actualE2605Pair_cont
#print axioms actual_E2605_K71_infinite_arithmetic_separation
#print axioms actual_E2605_K71_arithmetic_prime_evaluations
end
end CrossClosePair
