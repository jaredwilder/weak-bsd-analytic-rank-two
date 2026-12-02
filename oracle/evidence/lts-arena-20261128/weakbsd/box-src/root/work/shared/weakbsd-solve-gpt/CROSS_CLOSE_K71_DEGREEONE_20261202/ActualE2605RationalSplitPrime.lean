import ActualK71FrobDegreeOne
/-! Genuine rational-prime supply for actual E2605 rational Kummer
cocycle scalar separation: uses prime-zeta comparison with BASE ℚ,
not a synthetic finite-field sample or Chebotarev axiom. These primes
split in K71 and thus are NOT the inert K71 Kolyvagin primes. -/
namespace CrossClosePair
open CrossCloseMorning CrossCloseKummerFp CrossCloseKrull
open CrossCloseSah CrossCloseOdd GPT62Morning groupCohomology
open MorningKummerClose GPT62Cyclic NumberField
open CrossCloseNine CrossCloseCubic
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 500000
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
local instance : FiniteDimensional residualField71 actualNineField :=
  quotientField_finite actualE2605Pair actualE2605Pair_cont
local instance : NumberField actualNineField :=
  NumberField.of_module_finite residualField71 actualNineField
local instance : IsGalois residualField71 actualNineField :=
  quotientField_galois actualE2605Pair
local instance : FiniteDimensional K71 actualNineField :=
  FiniteDimensional.trans K71 residualField71 actualNineField
local instance : IsScalarTower K71 E actualNineField := IsScalarTower.of_algebraMap_eq' rfl
local instance : IsScalarTower K71 residualField71 E := IsScalarTower.of_algebraMap_eq' rfl
local instance : FiniteDimensional K71 E :=
  FiniteDimensional.left K71 E actualNineField
local instance : NumberField E := NumberField.of_module_finite K71 E
local instance : FiniteDimensional E actualNineField :=
  FiniteDimensional.right K71 E actualNineField
local instance : IsGalois E actualNineField :=
  IsGalois.tower_top_intermediateField (IntermediateField.fixedField actualNineLine)
local instance : actualNineLine.Normal :=
  firstNineLine_normal actualE2605Pair actualE2605Pair_cont actualE2605Pair_surj
local instance : IsScalarTower ℚ K71 E := IsScalarTower.of_algebraMap_eq' rfl

theorem actual_E2605_rational_degree_one_prime_supply :
    ¬ (goodCubicPrime ℚ E actualNineField).Finite :=
  infinitely_degree_one_cubic_inert ℚ E actualNineField
    actualE2605_cubic_step_degree

theorem rational_degree_one_implies_K71_degree_one
    (q:P E) (hq:q.asIdeal.inertiaDeg (O ℚ)=1) :
    q.asIdeal.inertiaDeg (O K71)=1 := by
  let q0 : Ideal (O K71) := q.asIdeal.under (O K71)
  letI : q.asIdeal.IsPrime := q.isPrime
  letI : q.asIdeal.LiesOver q0 := ⟨rfl⟩
  have ht := Ideal.inertiaDeg_tower (R:=O ℚ) q0 q.asIdeal
  have hd : q.asIdeal.inertiaDeg (O K71) ∣ 1 := by
    rw [←hq,ht]
    exact ⟨q0.inertiaDeg (O ℚ), by ring⟩
  exact Nat.dvd_one.mp hd

theorem true_E2605_rational_prime_Kummer_separation
    (q:P E) (hq:q∈goodCubicPrime ℚ E actualNineField) :
    ∃ (Q:P actualNineField)
      (g : actualNineField≃ₐ[residualField71]actualNineField),
      Q.asIdeal.under (O E)=q.asIdeal ∧
      IsArithFrobAt (O residualField71) g Q.asIdeal ∧
      firstCharacter (galNineEquiv actualE2605Pair
        actualE2605Pair_cont actualE2605Pair_surj g)=1 ∧
      secondCharacter (galNineEquiv actualE2605Pair
        actualE2605Pair_cont actualE2605Pair_surj g)≠1 := by
  apply actual_K71_degree_one_scalar_evaluations q
  exact ⟨rational_degree_one_implies_K71_degree_one q hq.1,hq.2⟩

theorem true_E2605_infinitely_rational_degree_one_separation :
    ¬ ({q:P E | q∈goodCubicPrime ℚ E actualNineField ∧
        ∃ (Q:P actualNineField)
          (g : actualNineField≃ₐ[residualField71]actualNineField),
          Q.asIdeal.under (O E)=q.asIdeal ∧
          IsArithFrobAt (O residualField71) g Q.asIdeal ∧
          firstCharacter (galNineEquiv actualE2605Pair
            actualE2605Pair_cont actualE2605Pair_surj g)=1 ∧
          secondCharacter (galNineEquiv actualE2605Pair
            actualE2605Pair_cont actualE2605Pair_surj g)≠1}).Finite := by
  intro hf
  apply actual_E2605_rational_degree_one_prime_supply
  apply hf.subset
  intro q hq
  exact ⟨hq,true_E2605_rational_prime_Kummer_separation q hq⟩

/-- The INFINITE set is now a set of distinct RATIONAL base primes,
not merely prime ideals in a finite extension: each p has a genuine
prime q of E above it, with E2605 rational Kummer evaluations
0 and nonzero at arithmetic Frobenius of a higher prime Q. -/
def actual_E2605_rational_base_primes : Set (P ℚ) :=
  {p | ∃ q:P E, q∈goodCubicPrime ℚ E actualNineField ∧
        below ℚ E q=p ∧
        ∃ (Q:P actualNineField)
          (g:actualNineField≃ₐ[residualField71]actualNineField),
          Q.asIdeal.under (O E)=q.asIdeal ∧
          IsArithFrobAt (O residualField71) g Q.asIdeal ∧
          firstCharacter (galNineEquiv actualE2605Pair
            actualE2605Pair_cont actualE2605Pair_surj g)=1 ∧
          secondCharacter (galNineEquiv actualE2605Pair
            actualE2605Pair_cont actualE2605Pair_surj g)≠1}

/-- Unconditionally infinitely many DISTINCT rational primes admit a
genuine separating Frobenius for the E2605 rational rank-three Kummer
pair. Finite-to-one of ideal-prime projection is kernel-certified. -/
theorem actual_E2605_infinitely_many_rational_base_primes :
    ¬ actual_E2605_rational_base_primes.Finite := by
  intro hf
  have he : (overBad ℚ E actual_E2605_rational_base_primes).Finite :=
    finite_overBad ℚ E actual_E2605_rational_base_primes hf
  apply actual_E2605_rational_degree_one_prime_supply
  apply he.subset
  intro q hq
  refine ⟨hq,?_⟩
  exact ⟨q,hq,rfl,true_E2605_rational_prime_Kummer_separation q hq⟩

#print axioms actual_E2605_rational_degree_one_prime_supply
#print axioms rational_degree_one_implies_K71_degree_one
#print axioms true_E2605_rational_prime_Kummer_separation
#print axioms true_E2605_infinitely_rational_degree_one_separation
#print axioms actual_E2605_infinitely_many_rational_base_primes
end
end CrossClosePair
