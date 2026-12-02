import PanelLogAll
import SupportedRowCore
import E2605SignedSupport
import SignedOriginalPanelCore
import RowsCertificate
import E2605OriginalWitnessReduction
import E2605OriginalNoFarError
/-!
SHARPEST ACTUAL E2605 RANK-THREE CONDITIONAL CLOSE:
  the 618 original real-log endpoints, 617 true witness rows, positive
  global arithmetic margin, first 100000 ACTUAL elliptic L-function
  coefficients, and exact integral/tail bounds are assembled.

The only open inputs are the Gross--Zagier--Kolyvagin rank-one theorem
(unformalized) and 617 genuinely finite signed supported Fourier
inequalities. The latter involve ONLY exponents n congruent to 1 mod4
and coprime to 2605: 19962 eligible out of 100000.

This does NOT prove the full BSD conjecture, nor E2605 unconditionally.
No external numerical data are accepted as Lean axioms.
-/
namespace GPT6RealPanelLog
open GPT6WitnessBridge GPT6CloseRankThree GPT6CloseGrid
open GPT6CloseActualEuler GPT6SignedBridge GPT6CM
open FearlessGridWitness FearlessSquarefreeAnalytic Finset
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

/-- The finite 617-row analytic receipt, in exactly its smallest remaining
form, gives genuine E2605 weak BSD, assuming the published GZK rank-one
implication. No other quantitative, continuity, coefficient-support,
exp/log or integral-tail assumptions remain. -/
theorem E2605_weakBSD_of_617_supported_signed_receipts
    (hGZK : PublishedGZK2605)
    (hSigned : ∀ i < 617,
      (((witnessRow i).p-(witnessRow i).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 100000,
         GPT6SignedBridge.posPart a n *
           (FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (i+1)))^n) -
      (∑ n ∈ eligible 100000,
         GPT6SignedBridge.negPart a n *
           (FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode i))^n)) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (W 2605).toAffine := by
  apply GPT6WitnessBridge.E2605_BSD_of_original_617_real_panels hGZK
  intro i hi
  exact original_panel_of_supported_signed_bound_with_log i hi
    (all_original_617_real_log_panels i hi) (hSigned i hi)


/-- Stronger collaborative end-to-end close: imports the other GPT
team's proof that the entire remote tail integral is NONNEGATIVE,
so the original positive panel witness requires *no* far-error
subtraction at all. The only two remaining inputs are STILL the
617 concrete supported Fourier lower inequalities and formalized GZK. -/
theorem E2605_weakBSD_of_617_supported_receipts_no_far_error
    (hGZK : PublishedGZK2605)
    (hSigned : ∀ i < 617,
      (((witnessRow i).p-(witnessRow i).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 100000,
         GPT6SignedBridge.posPart a n *
           (FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (i+1)))^n) -
      (∑ n ∈ eligible 100000,
         GPT6SignedBridge.negPart a n *
           (FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode i))^n)) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (W 2605).toAffine := by
  apply GPT6SignedBridge.E2605_BSD_of_original_grid_positive_no_far_error hGZK
  intro i hi
  exact original_panel_of_supported_signed_bound_with_log i hi
    (all_original_617_real_log_panels i hi) (hSigned i hi)

#print axioms E2605_weakBSD_of_617_supported_signed_receipts
#print axioms E2605_weakBSD_of_617_supported_receipts_no_far_error
end GPT6RealPanelLog
