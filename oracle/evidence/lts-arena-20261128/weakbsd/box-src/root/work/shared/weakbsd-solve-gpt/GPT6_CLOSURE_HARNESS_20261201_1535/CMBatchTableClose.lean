import CMBatchActualE2605
import CMTableGate21
import CoarseHornerAll
/-!
Full TEAM BSD coefficient-certificate close from ONE EXECUTABLE batched
CM histogram, not ~19962 separate one-dimensional lattice scans.

The only open numerical premise is equality of two finite polynomials
using coefficients from an executable single-pass histogram with a
proven correctness theorem for EVERY original E2605 LFunction index.
The true output is weak BSD(E2605), STILL conditional on both the
finite coefficient table identity and formalized published GZK.
The unrestricted weak BSD conjecture remains OPEN.
-/
namespace GPT6CMHistogram
open Finset FearlessSquarefreeAnalytic GPT6CM GPT6ShortGrid
open GPT6WitnessBridge GPT6SignedBridge GPT6CloseActualEuler
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

/-- The remaining concrete finite verification target, phrased purely
in terms of one shared executable Gaussian histogram array. No unknown
real elliptic L-function values or GZK inside this numerical proposition. -/
def ExactBatchCMPolynomialTable : Prop :=
  ∀ q : ℝ,
    ((∑ k ∈ eligible 100000,
       GPT6SignedBridge.posPart batchE2605Coefficient k*q^k) =
         GPT6FixedPoint.evaluateTerms
           (GPT6FixedPoint.decodeGaps 1 posHornerWeights) q) ∧
    ((∑ k ∈ eligible 100000,
       GPT6SignedBridge.negPart batchE2605Coefficient k*q^k) =
         GPT6FixedPoint.evaluateTerms
           (GPT6FixedPoint.decodeGaps 9 negHornerWeights) q)

/-- Fully proved, exact equivalence of the batched array certificate
to the original one-dimensional CM polynomial receipt used by peers. -/
theorem batch_table_implies_original_exact_CM_table
    (hBatch : ExactBatchCMPolynomialTable) :
    GPT6ShortGrid.ExactE2605CMCoefficientTable := by
  intro q
  have hCoeff (n : ℕ) (hn : n ∈ eligible 100000) :
      GPT6FastE2605.fastE2605Coeff1D n = batchE2605Coefficient n := by
    have hfast := GPT6CM.E2605_all_eligible_coefficients_fast1D n hn
    have hbatch := batch_coefficients_equal_actual_fourier_on_eligible n hn
    exact hfast.symm.trans hbatch
  have hP :
      (∑ k ∈ eligible 100000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D k*q^k) =
      (∑ k ∈ eligible 100000,
        GPT6SignedBridge.posPart batchE2605Coefficient k*q^k) := by
    apply Finset.sum_congr rfl
    intro k hk
    simp only [GPT6SignedBridge.posPart, hCoeff k hk]
  have hN :
      (∑ k ∈ eligible 100000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D k*q^k) =
      (∑ k ∈ eligible 100000,
        GPT6SignedBridge.negPart batchE2605Coefficient k*q^k) := by
    apply Finset.sum_congr rfl
    intro k hk
    simp only [GPT6SignedBridge.negPart, hCoeff k hk]
  obtain ⟨hbP,hbN⟩ := hBatch q
  exact ⟨hP.trans hbP, hN.trans hbN⟩

/-- STRONGEST production CM certificate endpoint from our collaboration:
Rank-three E2605 weak BSD from ONE explicit finite batched CM array
certificate and the published GZK rank-one implication; all other 21
real integrations, exponential brackets, sparse Horner arithmetic and
elliptic coefficient bridges are genuine Lean kernel theorems. -/
theorem E2605_weakBSD_of_one_pass_CM_batch_and_GZK
    (hGZK : GPT6CloseRankThree.PublishedGZK2605)
    (hBatch : ExactBatchCMPolynomialTable) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (W 2605).toAffine :=
  GPT6ShortGrid.E2605_weakBSD_of_exact_CM_table_and_published_GZK
    hGZK (batch_table_implies_original_exact_CM_table hBatch)

#print axioms batch_table_implies_original_exact_CM_table
#print axioms E2605_weakBSD_of_one_pass_CM_batch_and_GZK
end GPT6CMHistogram
