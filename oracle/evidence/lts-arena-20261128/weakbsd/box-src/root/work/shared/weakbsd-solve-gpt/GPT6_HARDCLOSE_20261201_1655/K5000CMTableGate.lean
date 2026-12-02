import K5000HornerData
import E2605FastSparseAllCutoffs
import SignedSparsePanel
import Mathlib
/-!
SOLVE K5000 final finite numerical wall:
A SINGLE exact Gaussian one-dimensional CM polynomial table identity,
valid at ALL real q, suffices to discharge every 128 signed actual
E2605 Fourier panel inequalities. It will be proved from 998 peer
kernel certificates, not assumed or backed by an external oracle.
Avoids re-evaluating the original actual L-function inside 527-term
sparse Horner kernel typechecking.
-/
namespace GPT6HardClose
open GPT6CloseActualEuler GPT6CloseGrid GPT6SignedBridge GPT6CM
open GPT6FixedPoint GPT6FastHarness FearlessSquarefreeAnalytic Finset
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

def ExactK5000CMCoefficientTable : Prop :=
  ∀ q : ℝ,
    ((∑ k ∈ eligible 5000,
       GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D k * q^k) =
       GPT6FixedPoint.evaluateTerms k5PosPairs q) ∧
    ((∑ k ∈ eligible 5000,
       GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D k * q^k) =
       GPT6FixedPoint.evaluateTerms k5NegPairs q)

theorem k5PN_nonneg (i:ℕ) (hi:i<128) :
    0 ≤ (k5Cell i).p ∧ 0 ≤ (k5Cell i).n := by
  interval_cases i <;> decide

theorem k5_signed_panel_of_exact_CM_table
    (hTable : ExactK5000CMCoefficientTable)
    (i:ℕ) (hi:i<128)
    (q0lo q0hi q1lo q1hi:ℕ)
    (hq0lo : ((q0lo:ℕ):ℝ)/k5CoefficientScale ≤
       FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node i))
    (hq0hi : FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node i) ≤
       ((q0hi:ℕ):ℝ)/k5CoefficientScale)
    (hq1lo : ((q1lo:ℕ):ℝ)/k5CoefficientScale ≤
       FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node (i+1)))
    (hq1hi : FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node (i+1)) ≤
       ((q1hi:ℕ):ℝ)/k5CoefficientScale)
    (hHorPos : sparseNodeLower k5CoefficientScale q1lo
       1 k5PosWeights = (k5Cell i).p.toNat)
    (hHorNeg : sparseNodeUpper k5CoefficientScale q0hi
       9 k5NegWeights = (k5Cell i).n.toNat) :
    (((k5Cell i).p-(k5Cell i).n:ℤ):ℝ)/
       (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (i+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node i))^n) := by
  have hS : 0 < k5CoefficientScale := by decide
  obtain ⟨hp0,hn0⟩ := k5PN_nonneg i hi
  have hpos : (∑ k ∈ eligible 5000,
      GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D k *
       (FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node (i+1)))^k) =
      evaluateTerms (decodeGaps 1 k5PosWeights)
          (FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node (i+1))) :=
    (hTable _).1
  have hneg : (∑ k ∈ eligible 5000,
      GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D k *
       (FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node i))^k) =
      evaluateTerms (decodeGaps 9 k5NegWeights)
          (FearlessSeriesBracket.q FearlessExplicit2605.C (k5Node i)) :=
    (hTable _).2
  have hp : (((k5Cell i).p.toNat:ℕ):ℝ)/k5CoefficientScale ≤
      ((sparseNodeLower k5CoefficientScale q1lo 1 k5PosWeights:ℕ):ℝ)/
        k5CoefficientScale := by rw [hHorPos]
  have hn : ((sparseNodeUpper k5CoefficientScale q0hi 9 k5NegWeights:ℕ):ℝ)/
      k5CoefficientScale ≤ (((k5Cell i).n.toNat:ℕ):ℝ)/k5CoefficientScale := by
      rw [hHorNeg]
  have hSigned := GPT6SignedBridge.finite_signed_euler_lower_from_sparse_integer_receipts
      GPT6FastE2605.fastE2605Coeff1D (eligible 5000)
      FearlessExplicit2605.C (k5Node i) (k5Node (i+1))
      k5CoefficientScale q0lo q0hi q1lo q1hi
      (k5Cell i).p.toNat (k5Cell i).n.toNat
      1 9 k5PosWeights k5NegWeights
      hS hq0lo hq0hi hq1lo hq1hi hpos hneg hp hn
  have hP : ((k5Cell i).p.toNat:ℤ) = (k5Cell i).p :=
    Int.toNat_of_nonneg hp0
  have hN : ((k5Cell i).n.toNat:ℤ) = (k5Cell i).n :=
    Int.toNat_of_nonneg hn0
  rw [hP,hN] at hSigned
  have hscale : (k5CoefficientScale:ℝ) =
      (FearlessGridWitness.S:ℝ) := by
    exact_mod_cast k5CoefficientScale_eq_original
  rw [hscale] at hSigned
  rw [GPT6SignedBridge.signed_lowerSum_as_two_nonnegative_polynomials] at hSigned
  exact hSigned

#print axioms k5PN_nonneg
#print axioms k5_signed_panel_of_exact_CM_table
end GPT6HardClose
