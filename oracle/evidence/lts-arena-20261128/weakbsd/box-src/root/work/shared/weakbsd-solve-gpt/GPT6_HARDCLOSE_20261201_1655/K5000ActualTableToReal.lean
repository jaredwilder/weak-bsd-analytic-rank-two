import K5000CompleteActualTableHier
import K5000CMTableGate
import FinitePolynomialListBridge
import Mathlib
/-!
SOLVE full 5000 genuine elliptic signed polynomial table closure.
998 old peer Gaussian CM kernel values assembled into 40 groups
and one exact list identity. The real polynomial identity holds
for EVERY q, and is proved from only those previous true values and
the exactly decoded K5000 signed exponent/weight Horner data.
No untrusted coefficient oracle, no numerical premise, no GZK.
-/
namespace GPT6HardClose
open GPT6CoeffTable GPT6FixedPoint GPT6CM GPT6CloseActualEuler
open GPT6SignedBridge Finset
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000

def k5ComputableEligible : List ℕ :=
  (List.range 5001).filter
    (fun n => 1 ≤ n ∧ n%4=1 ∧ ¬5 ∣ n ∧ ¬521 ∣ n)

private theorem selected_5000_iff_bounds (n : ℕ) :
    n ∈ GPT6CloseActualEuler.selected 5000 ↔ 1 ≤ n ∧ n ≤ 5000 := by
  change n ∈ (Finset.range 5000).image Nat.succ ↔ _
  rw [Finset.mem_image]
  constructor
  · rintro ⟨k,hk,hkn⟩
    rw [Finset.mem_range] at hk
    omega
  · rintro ⟨hn1,hn2⟩
    refine ⟨n-1, ?_, ?_⟩
    · simp only [Finset.mem_range]
      omega
    · omega

theorem k5_computable_mem_iff_selected (n:ℕ) :
    n ∈ k5ComputableEligible ↔ n ∈ eligible 5000 := by
  unfold k5ComputableEligible eligible
  simp only [List.mem_filter,List.mem_range,decide_eq_true_eq]
  rw [Finset.mem_filter,selected_5000_iff_bounds]
  change (n<5001 ∧ 1≤n ∧ n%4=1 ∧ ¬5 ∣ n ∧ ¬521 ∣ n) ↔
      ((1≤n ∧ n≤5000) ∧ (n%4=1 ∧ ¬5 ∣ n ∧ ¬521 ∣ n))
  omega

theorem k5AllIndices_exact_expected_support :
    k5AllIndices = k5ComputableEligible := by decide

theorem k5AllIndices_toFinset_eq_actual_support :
    k5AllIndices.toFinset = eligible 5000 := by
  ext n
  rw [List.mem_toFinset,k5AllIndices_exact_expected_support]
  exact k5_computable_mem_iff_selected n

theorem K5000ExactRealCMTable_no_numeric_assumptions :
    ExactK5000CMCoefficientTable := by
  have hPos : GPT6CoeffTable.positiveTermsOf
        GPT6FastE2605.fastE2605Coeff1D k5AllIndices =
      GPT6FixedPoint.decodeGaps 1 k5PosWeights := by
    rw [GPT6CoeffTable.positiveTermsOf_eq_positivePairsOf_map,
        k5AllActualCoefficients, k5AllPositiveMatchesHorner]
    rfl
  have hNeg : GPT6CoeffTable.negativeTermsOf
        GPT6FastE2605.fastE2605Coeff1D k5AllIndices =
      GPT6FixedPoint.decodeGaps 9 k5NegWeights := by
    rw [GPT6CoeffTable.negativeTermsOf_eq_negativePairsOf_map,
        k5AllActualCoefficients, k5AllNegativeMatchesHorner]
    rfl
  intro q
  have hpolyPos := GPT6CoeffTable.eval_positiveTermsOf
    GPT6FastE2605.fastE2605Coeff1D k5AllIndices q
  rw [hPos] at hpolyPos
  have hsumPos := List.sum_toFinset
    (fun n:ℕ => GPT6SignedBridge.posPart
      GPT6FastE2605.fastE2605Coeff1D n * q^n)
    k5AllIndicesNoDup
  rw [← hsumPos, k5AllIndices_toFinset_eq_actual_support] at hpolyPos
  have hpolyNeg := GPT6CoeffTable.eval_negativeTermsOf
    GPT6FastE2605.fastE2605Coeff1D k5AllIndices q
  rw [hNeg] at hpolyNeg
  have hsumNeg := List.sum_toFinset
    (fun n:ℕ => GPT6SignedBridge.negPart
      GPT6FastE2605.fastE2605Coeff1D n * q^n)
    k5AllIndicesNoDup
  rw [← hsumNeg,k5AllIndices_toFinset_eq_actual_support] at hpolyNeg
  exact ⟨hpolyPos.symm,hpolyNeg.symm⟩

#print axioms k5_computable_mem_iff_selected
#print axioms k5AllIndices_exact_expected_support
#print axioms k5AllIndices_toFinset_eq_actual_support
#print axioms K5000ExactRealCMTable_no_numeric_assumptions
end GPT6HardClose
