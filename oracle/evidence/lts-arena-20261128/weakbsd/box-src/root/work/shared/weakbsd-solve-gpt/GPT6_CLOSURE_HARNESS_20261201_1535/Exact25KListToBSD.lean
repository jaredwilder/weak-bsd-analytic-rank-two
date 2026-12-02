import CoefficientData25K
import FinitePolynomialListBridge
import Exact25kCMTableGate
import E2605FastOneDimAllCoefficients
/-!
SHARP MATHEMATICAL CLOSURE: ONE finite LIST equality of all 4991
possible 25k elliptic coefficients implies the two signed *real*
polynomial identities needed for the rank-three E2605 third moment,
and hence E2605 weak BSD from only the separate published GZK premise.

The polynomial bridge, pointwise identity of actual LFunction with the
certified 1D evaluator, list support, sparse gap encoding, 22 true real
q brackets, 42 exact Horner checks, variable-error tail, positive
21-cell witness and remote integral are all proved by the Lean kernel.
The 4991-index LIST identity is exposed explicitly, NOT assumed solved
until all independently checked coefficient shard lemmas are composed.
-/
namespace GPT6CoeffTable25K
open GPT6CoeffTable GPT6CoeffTableData25K
open GPT6Fast25K GPT6CloseActualEuler GPT6SignedBridge
open GPT6CM GPT6FixedPoint FearlessSquarefreeAnalytic Finset
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

/-- The precise, executable mathematical statement left after
optimizing the entire 25k coefficient work into batch-shard proofs. -/
def Exact25kCandidateListCertificate : Prop :=
    candidateIndices.map (fun n =>
       (n, GPT6FastE2605.fastE2605Coeff1D n)) = candidatePairs

/-- True membership in the original sparse finite Fourier cutoff. -/
private theorem selected25000_iff_bounds (n : ℕ) :
    n ∈ GPT6CloseActualEuler.selected 25000 ↔ 1 ≤ n ∧ n ≤ 25000 := by
  change n ∈ (Finset.range 25000).image Nat.succ ↔ _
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

private theorem expectedIndices_membership (n : ℕ) :
    n ∈ expectedIndices ↔ 1 ≤ n ∧ n ≤ 25000 ∧ GPT6CM.allowableExponent n := by
  unfold expectedIndices GPT6CM.allowableExponent
  simp only [List.mem_filter,List.mem_range]
  simp only [decide_eq_true_eq]
  omega

/-- The literal candidate index List has exactly the same members as
the mathematically defined E2605 supported first 25k exponents. -/
theorem candidateIndices_toFinset_eq_eligible :
    candidateIndices.toFinset = GPT6Fast25K.eligible25k := by
  ext n
  rw [List.mem_toFinset, all_supported_indices_exact,
      expectedIndices_membership]
  change (1 ≤ n ∧ n ≤ 25000 ∧ GPT6CM.allowableExponent n) ↔
    n ∈ GPT6Fast25K.eligible25k
  simp only [GPT6Fast25K.eligible25k, Finset.mem_filter,
    selected25000_iff_bounds]
  tauto

private theorem candidate_elliptic_equals_fast (n : ℕ)
    (hn : n ∈ candidateIndices) :
    GPT6CloseActualEuler.a n = GPT6FastE2605.fastE2605Coeff1D n := by
  have helig : n ∈ GPT6Fast25K.eligible25k := by
    rw [←candidateIndices_toFinset_eq_eligible]
    exact List.mem_toFinset.mpr hn
  have hsel : n ∈ GPT6CloseActualEuler.selected 25000 :=
    (Finset.mem_filter.mp helig).1
  have hn0 : n ≠ 0 := by
    have hb := (selected25000_iff_bounds n).mp hsel
    omega
  exact GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate n hn0

private theorem positiveTerms_map_pairs (g : ℕ → ℤ) (L : List ℕ) :
    positiveTermsOf g L = positivePairsOf (L.map (fun n => (n,g n))) := by
  unfold positiveTermsOf positivePairsOf
  rw [List.filterMap_map]
  rfl

private theorem negativeTerms_map_pairs (g : ℕ → ℤ) (L : List ℕ) :
    negativeTermsOf g L = negativePairsOf (L.map (fun n => (n,g n))) := by
  unfold negativeTermsOf negativePairsOf
  rw [List.filterMap_map]
  rfl

/-- The entire REAL CM coefficient-table identity at EVERY q follows
from one KERNEL-checkable equality of the 4991 executable integer
coefficients to the untrusted candidate List. -/
theorem actual_E2605_25k_polynomials_of_list_certificate
    (hList : Exact25kCandidateListCertificate) :
    GPT6Fast25K.Exact25kCMCoefficientTable := by
  have hPos :
      positiveTermsOf GPT6CloseActualEuler.a candidateIndices =
        decodeGaps 1 posHornerWeights25K := by
    rw [positiveTermsOf_congr
      GPT6CloseActualEuler.a GPT6FastE2605.fastE2605Coeff1D
      candidateIndices candidate_elliptic_equals_fast,
      positiveTerms_map_pairs, hList]
    exact all_positive_sparse_data_exact
  have hNeg :
      negativeTermsOf GPT6CloseActualEuler.a candidateIndices =
        decodeGaps 9 negHornerWeights25K := by
    rw [negativeTermsOf_congr
      GPT6CloseActualEuler.a GPT6FastE2605.fastE2605Coeff1D
      candidateIndices candidate_elliptic_equals_fast,
      negativeTerms_map_pairs, hList]
    exact all_negative_sparse_data_exact
  intro q
  have hPosSum :
      evaluateTerms (positiveTermsOf GPT6CloseActualEuler.a candidateIndices) q =
        ∑ n ∈ GPT6Fast25K.eligible25k,
          GPT6SignedBridge.posPart GPT6CloseActualEuler.a n * q^n := by
    rw [eval_positiveTermsOf]
    have h := List.sum_toFinset
      (fun n : ℕ => GPT6SignedBridge.posPart GPT6CloseActualEuler.a n * q^n)
      candidate_index_nodup
    rw [candidateIndices_toFinset_eq_eligible] at h
    exact h.symm
  have hNegSum :
      evaluateTerms (negativeTermsOf GPT6CloseActualEuler.a candidateIndices) q =
        ∑ n ∈ GPT6Fast25K.eligible25k,
          GPT6SignedBridge.negPart GPT6CloseActualEuler.a n * q^n := by
    rw [eval_negativeTermsOf]
    have h := List.sum_toFinset
      (fun n : ℕ => GPT6SignedBridge.negPart GPT6CloseActualEuler.a n * q^n)
      candidate_index_nodup
    rw [candidateIndices_toFinset_eq_eligible] at h
    exact h.symm
  constructor
  · rw [←hPosSum, hPos]
  · rw [←hNegSum, hNeg]

/-- All analytic/E2605 numeric issues are discharged from the
EXPLICIT finite 4991-coefficient kernel certificate. The single
remaining substantive mathematical prerequisite is the published,
currently unformalized rank-one Gross--Zagier--Kolyvagin theorem. -/
theorem E2605_weakBSD_of_exact_4991_coefficient_receipt_and_GZK
    (hGZK : GPT6CloseRankThree.PublishedGZK2605)
    (hList : Exact25kCandidateListCertificate) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (W 2605).toAffine :=
  GPT6Fast25K.E2605_weakBSD_of_exact_25k_table_and_GZK
    hGZK (actual_E2605_25k_polynomials_of_list_certificate hList)

#print axioms candidateIndices_toFinset_eq_eligible
#print axioms actual_E2605_25k_polynomials_of_list_certificate
#print axioms E2605_weakBSD_of_exact_4991_coefficient_receipt_and_GZK
end GPT6CoeffTable25K
