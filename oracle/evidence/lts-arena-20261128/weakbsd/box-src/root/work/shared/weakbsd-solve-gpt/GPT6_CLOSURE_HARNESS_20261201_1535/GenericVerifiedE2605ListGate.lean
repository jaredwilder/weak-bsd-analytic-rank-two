import SupportMembership25K
import PairListSemantics
import FinitePolynomialListBridge
import Exact25kCMTableGate
import E2605FastOneDimAllCoefficients
/-!
CERTIFIED GENERIC TABLE-CLOSURE ENGINE FOR ACTUAL E2605 BSD.
Five data-only premises (finite supported exponent List, Nodup, true
list values, positive and negative signed gap encodings) entail the
FULL exact real Fourier coefficient polynomial identities at EVERY
real q, not merely numerically sampled points.

This is the generic glue that imports all 4991 true kernel-checked
coefficients from sibling shards without expanding their arithmetic
again. Assumptions are exposed; only the final instantiated theorem
will discharge them using the separately compiled 44 groups.
-/
namespace GPT6CoeffTable25K
open GPT6CoeffTable GPT6FixedPoint GPT6Fast25K GPT6SignedBridge
open GPT6CM GPT6CloseActualEuler FearlessSquarefreeAnalytic Finset
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

/-- The actual E2605 L-function coefficients agree with our
kernel-verified fast one-dimensional CM evaluator on every index in
the original 25000-term cutoff. This theorem uses NO coefficient list. -/
theorem true_E2605_fast_coefficients_on_supported_index
    (n : ℕ) (hn : n ∈ eligible25k) :
    GPT6CloseActualEuler.a n = GPT6FastE2605.fastE2605Coeff1D n := by
  have hsel : n ∈ selected 25000 := (Finset.mem_filter.mp hn).1
  change n ∈ (Finset.range 25000).image Nat.succ at hsel
  obtain ⟨k,hk,hkn⟩ := Finset.mem_image.mp hsel
  have hn0 : n ≠ 0 := by omega
  exact GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate n hn0

/-- Every certified coefficient List proving the FIVE finite structural
conditions closes the REAL coefficient table for all real q. -/
theorem exact_25k_E2605_CM_polynomials_of_verified_lists
    (L : List ℕ) (P : List (ℕ × ℤ))
    (hSupport : L.toFinset = eligible25k)
    (hNodup : L.Nodup)
    (hValues : L.map (fun n => (n,GPT6FastE2605.fastE2605Coeff1D n)) = P)
    (hPos : GPT6CoeffTable.positivePairsOf P =
       decodeGaps 1 posHornerWeights25K)
    (hNeg : GPT6CoeffTable.negativePairsOf P =
       decodeGaps 9 negHornerWeights25K) :
    Exact25kCMCoefficientTable := by
  have hCoeff : ∀ n ∈ L,
      GPT6CloseActualEuler.a n = GPT6FastE2605.fastE2605Coeff1D n := by
    intro n hn
    exact true_E2605_fast_coefficients_on_supported_index n
      (by rw [← hSupport]; exact List.mem_toFinset.mpr hn)
  have hPositive :
      GPT6CoeffTable.positiveTermsOf GPT6CloseActualEuler.a L =
        decodeGaps 1 posHornerWeights25K := by
    rw [GPT6CoeffTable.positiveTermsOf_congr
      GPT6CloseActualEuler.a GPT6FastE2605.fastE2605Coeff1D L hCoeff,
      GPT6CoeffTable.positiveTermsOf_eq_positivePairsOf_map, hValues]
    exact hPos
  have hNegative :
      GPT6CoeffTable.negativeTermsOf GPT6CloseActualEuler.a L =
        decodeGaps 9 negHornerWeights25K := by
    rw [GPT6CoeffTable.negativeTermsOf_congr
      GPT6CloseActualEuler.a GPT6FastE2605.fastE2605Coeff1D L hCoeff,
      GPT6CoeffTable.negativeTermsOf_eq_negativePairsOf_map, hValues]
    exact hNeg
  intro q
  have hPolyPos := GPT6CoeffTable.eval_positiveTermsOf
    GPT6CloseActualEuler.a L q
  rw [hPositive] at hPolyPos
  have hSumPos := List.sum_toFinset
    (fun n : ℕ => GPT6SignedBridge.posPart GPT6CloseActualEuler.a n * q^n)
    hNodup
  rw [← hSumPos, hSupport] at hPolyPos
  have hPolyNeg := GPT6CoeffTable.eval_negativeTermsOf
    GPT6CloseActualEuler.a L q
  rw [hNegative] at hPolyNeg
  have hSumNeg := List.sum_toFinset
    (fun n : ℕ => GPT6SignedBridge.negPart GPT6CloseActualEuler.a n * q^n)
    hNodup
  rw [← hSumNeg, hSupport] at hPolyNeg
  exact ⟨hPolyPos.symm, hPolyNeg.symm⟩

#print axioms true_E2605_fast_coefficients_on_supported_index
#print axioms exact_25k_E2605_CM_polynomials_of_verified_lists
end GPT6CoeffTable25K
