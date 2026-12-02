import SignedFourierSplit
/-!
EXACT soundness bridge from a fixed-point integer signed Fourier record
to the TRUE continuous E2605 signed heat-kernel endpoint lower sum.
Unlike previous generic interval modules, this theorem takes the ORIGINAL
p/n integer lower/upper readings as inputs and proves they imply exactly
the hSigned obligation of GPT6WitnessBridge.SignedOriginalPanelCore.
Remaining finite tasks: verifying coefficient-gap encoding and concrete
per-node integer comparisons. No numerical axioms admitted.
-/
namespace GPT6SignedBridge
open GPT6FixedPoint GPT6CloseGrid GPT6CloseActualEuler
open Finset

theorem finite_signed_euler_lower_from_sparse_integer_receipts
    (a : ℕ → ℤ) (T : Finset ℕ) (c t0 t1 : ℝ)
    (S q0lo q0hi q1lo q1hi p n posMin negMin : ℕ)
    (posWS negWS : List (ℕ × ℕ))
    (hS : 0 < S)
    (hq0lo : (q0lo:ℝ)/S ≤ FearlessSeriesBracket.q c t0)
    (hq0hi : FearlessSeriesBracket.q c t0 ≤ (q0hi:ℝ)/S)
    (hq1lo : (q1lo:ℝ)/S ≤ FearlessSeriesBracket.q c t1)
    (hq1hi : FearlessSeriesBracket.q c t1 ≤ (q1hi:ℝ)/S)
    (hpos : (∑ k ∈ T, posPart a k * (FearlessSeriesBracket.q c t1)^k) =
       evaluateTerms (decodeGaps posMin posWS) (FearlessSeriesBracket.q c t1))
    (hneg : (∑ k ∈ T, negPart a k * (FearlessSeriesBracket.q c t0)^k) =
       evaluateTerms (decodeGaps negMin negWS) (FearlessSeriesBracket.q c t0))
    (hp : (p:ℝ)/S ≤
       ((sparseNodeLower S q1lo posMin posWS:ℕ):ℝ)/S)
    (hn : ((sparseNodeUpper S q0hi negMin negWS:ℕ):ℝ)/S ≤ (n:ℝ)/S) :
    (((p:ℤ)-(n:ℤ):ℤ):ℝ)/S ≤
      ∑ k ∈ T, GPT6CloseGrid.lowerTerm a c t0 t1 k := by
  obtain ⟨hposlo, _⟩ :=
    decoded_sparse_interval S q1lo q1hi posMin posWS hS
      (FearlessSeriesBracket.q c t1) hq1lo hq1hi
  obtain ⟨_, hneghi⟩ :=
    decoded_sparse_interval S q0lo q0hi negMin negWS hS
      (FearlessSeriesBracket.q c t0) hq0lo hq0hi
  rw [signed_lowerSum_as_two_nonnegative_polynomials, hpos, hneg]
  have hP : (p:ℝ)/S ≤
      evaluateTerms (decodeGaps posMin posWS) (FearlessSeriesBracket.q c t1) :=
    hp.trans hposlo
  have hN : evaluateTerms (decodeGaps negMin negWS) (FearlessSeriesBracket.q c t0)
      ≤ (n:ℝ)/S := hneghi.trans hn
  simpa only [Int.cast_sub, Int.cast_natCast, sub_div] using sub_le_sub hP hN

#print axioms finite_signed_euler_lower_from_sparse_integer_receipts
end GPT6SignedBridge
