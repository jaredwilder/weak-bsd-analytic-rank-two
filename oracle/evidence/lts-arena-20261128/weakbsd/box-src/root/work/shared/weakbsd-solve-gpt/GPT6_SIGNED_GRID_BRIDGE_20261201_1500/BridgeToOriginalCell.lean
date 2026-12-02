import SignedSparsePanel
import SignedOriginalPanelCore
/-!
CLOSE THE INTERFACE: the exact original fixed-point witness row
(for the real elliptic curve E2605), the 618 already-certified real
log/exponential endpoints, and the sparse Fourier certificate yield
the 617-panel actual integrand lower bound.

No proxy function, no hidden oracle. Still requires finite coefficient
encoding equalities and exact integer p/n receipt checks as premises,
plus actual real log/exp per-node certificates.
-/
namespace GPT6SignedBridge
open GPT6WitnessBridge GPT6FixedPoint GPT6CloseGrid GPT6CloseActualEuler
open FearlessGridWitness Finset

theorem E2605_actual_panel_of_sparse_receipt
    (v : FearlessGridWitness.Cell) (hv : FearlessGridWitness.valid v)
    (t0 t1 : ℝ)
    (ht0 : t0 = (v.a:ℝ)/(FearlessGridWitness.S:ℝ))
    (ht1 : t1 = (v.b:ℝ)/(FearlessGridWitness.S:ℝ))
    (hlogLo : (v.l:ℝ)/(FearlessGridWitness.S:ℝ) ≤ Real.log t0 ^ 3)
    (hlogHi : Real.log t1 ^ 3 ≤ (v.u:ℝ)/(FearlessGridWitness.S:ℝ))
    (hlogNN : 0 ≤ Real.log t0 ^ 3)
    (hlogMono : Real.log t0 ^ 3 ≤ Real.log t1 ^ 3)
    (T : Finset ℕ)
    (S q0lo q0hi q1lo q1hi p n posMin negMin : ℕ)
    (posWS negWS : List (ℕ × ℕ))
    (hS : 0 < S)
    (hSnum : (S:ℝ) = (FearlessGridWitness.S:ℝ))
    (hpraw : v.p = (p:ℤ)) (hnraw : v.n = (n:ℤ))
    (hq0lo : (q0lo:ℝ)/S ≤ FearlessSeriesBracket.q FearlessExplicit2605.C t0)
    (hq0hi : FearlessSeriesBracket.q FearlessExplicit2605.C t0 ≤ (q0hi:ℝ)/S)
    (hq1lo : (q1lo:ℝ)/S ≤ FearlessSeriesBracket.q FearlessExplicit2605.C t1)
    (hq1hi : FearlessSeriesBracket.q FearlessExplicit2605.C t1 ≤ (q1hi:ℝ)/S)
    (hpos : (∑ k ∈ T, posPart GPT6CloseActualEuler.a k *
       (FearlessSeriesBracket.q FearlessExplicit2605.C t1)^k) =
       evaluateTerms (decodeGaps posMin posWS)
         (FearlessSeriesBracket.q FearlessExplicit2605.C t1))
    (hneg : (∑ k ∈ T, negPart GPT6CloseActualEuler.a k *
       (FearlessSeriesBracket.q FearlessExplicit2605.C t0)^k) =
       evaluateTerms (decodeGaps negMin negWS)
         (FearlessSeriesBracket.q FearlessExplicit2605.C t0))
    (hpcheck : (p:ℝ)/S ≤ ((sparseNodeLower S q1lo posMin posWS:ℕ):ℝ)/S)
    (hncheck : ((sparseNodeUpper S q0hi negMin negWS:ℕ):ℝ)/S ≤ (n:ℝ)/S) :
    ((v.d:ℝ)/(FearlessGridWitness.S:ℝ)) ≤
      GPT6CloseRankThree.panelLower GPT6CloseActualEuler.a T t0 t1 (1/10000) := by
  apply GPT6WitnessBridge.row_signed_real_fourier_bound_implies_actual_panel
      v hv GPT6CloseActualEuler.a T t0 t1 ht0 ht1
      hlogLo hlogHi hlogNN hlogMono
  have hh := finite_signed_euler_lower_from_sparse_integer_receipts
      GPT6CloseActualEuler.a T FearlessExplicit2605.C t0 t1
      S q0lo q0hi q1lo q1hi p n posMin negMin posWS negWS
      hS hq0lo hq0hi hq1lo hq1hi hpos hneg hpcheck hncheck
  simpa only [hpraw, hnraw, Int.cast_sub, Int.cast_natCast, hSnum] using hh

#print axioms E2605_actual_panel_of_sparse_receipt
end GPT6SignedBridge
