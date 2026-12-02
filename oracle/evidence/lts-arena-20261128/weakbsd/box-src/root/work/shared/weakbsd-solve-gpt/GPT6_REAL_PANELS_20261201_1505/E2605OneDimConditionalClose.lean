import E2605SupportedBSDClose
import E2605OneDimSupported
/-!
FUSED Claude/GPT NUMERIC-BSD ENDPOINT:
  the actual rank-three E2605 weak BSD is proved (conditional on the
  published rank-one GZK theorem and 617 fully explicit finite
  one-dimensional sqrt-radius CM coefficient / real exponential arithmetic comparisons).
  All actual elliptic L-function coefficient matching, 618 original
  true real exp/log bounds, 617 geometry/volume rules, exact integer
  arithmetic margin, positive remote-integral tail, and full 100000
  Fourier cutoff truncation tail are independently kernel proved.

This is NOT unconditional E2605 BSD and NOT universal weak BSD.
-/
namespace GPT6RealPanelLog
open GPT6WitnessBridge GPT6CloseRankThree GPT6CloseGrid
open GPT6CloseActualEuler GPT6SignedBridge GPT6CM
open FearlessGridWitness FearlessSquarefreeAnalytic Finset
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

/-- The remaining 617 finite one-dimensional inequalities use *only* the provably
correct fast integer Gaussian square-root coefficient formula; no
infinite sums, no direct evaluation of actual E.LFunction or extra
numeric trust in the assumptions. Thus generated finite receipts can
be proven in Lean from the rational q endpoint brackets. -/
theorem E2605_weakBSD_of_617_fast_1D_sqrt_CM_comparisons
    (hGZK : PublishedGZK2605)
    (hFast : ∀ i < 617,
      (((witnessRow i).p-(witnessRow i).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 100000,
         GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
           (FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (i+1)))^n) -
      (∑ n ∈ eligible 100000,
         GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
           (FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode i))^n)) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (W 2605).toAffine := by
  apply E2605_weakBSD_of_617_supported_receipts_no_far_error hGZK
  intro i hi
  rw [GPT6CM.E2605_true_supported_positive_fast1D,
      GPT6CM.E2605_true_supported_negative_fast1D]
  exact hFast i hi

#print axioms E2605_weakBSD_of_617_fast_1D_sqrt_CM_comparisons
end GPT6RealPanelLog
