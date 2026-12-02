import CMGrid383
import E2605OneDimConditionalClose
import E2605OneDimSupported
/-!
SHARP COMBINED TEAM ENDPOINT: original E2605 weak BSD from 383, not 617,
true finite signed *one-dimensional CM* coefficient comparisons and the
explicit unformalized rank-one Gross--Zagier--Kolyvagin implication.

Every original real log/exp endpoint, original integer row geometry and
positive prefix, coefficient sparsity, 1D CM coefficient identity,
uniform infinite 100k series tail, and full remote heat integral sign
are already kernel-checked by teammates. No assumed coefficient list.
Only 383 real finite panel inequalities and classical GZK remain.
This DOES NOT settle universal weak BSD or E2605 unconditionally.
-/
namespace GPT6Fast383
open GPT6WitnessBridge GPT6CloseRankThree GPT6CloseGrid
open GPT6CloseActualEuler GPT6SignedBridge GPT6CM
open FearlessGridWitness FearlessSquarefreeAnalytic Finset
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

/-- The actual, original E2605 weak BSD follows from ONLY 383 finite
one-dimensional exact-CM signed analytic lower checks plus formalized
GZK. The 383 integral grid rows and the entire remaining infinite heat
integral are already mathematically discharged in the kernel. -/
theorem E2605_weakBSD_of_383_1D_certificates
    (hGZK : PublishedGZK2605)
    (hFast : ∀ i < 383,
      (((witnessRow i).p-(witnessRow i).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 100000,
         GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
           (FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (i+1)))^n) -
      (∑ n ∈ eligible 100000,
         GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
           (FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode i))^n)) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (W 2605).toAffine := by
  apply GPT6ShortGrid.E2605_of_383_original_real_panels hGZK
  intro i hi
  have hReal := GPT6RealPanelLog.all_original_617_real_log_panels i (by omega)
  apply GPT6RealPanelLog.original_panel_of_supported_signed_bound_with_log i (by omega) hReal
  rw [GPT6CM.E2605_true_supported_positive_fast1D,
      GPT6CM.E2605_true_supported_negative_fast1D]
  exact hFast i hi

#print axioms E2605_weakBSD_of_383_1D_certificates
end GPT6Fast383
