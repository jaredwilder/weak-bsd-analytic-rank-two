import E2605NoFarError
import E2605OriginalWitnessReduction
/-!
EXACT ORIGINAL E2605 RANK-THREE 617-CELL CERTIFICATE, new strong version.
A true unconditional analytic theorem has shown that the remaining
infinite tail integral is NONNEGATIVE (not merely >=-1).
Here the ONLY two remaining hypotheses are (1) formalized published GZK
and (2) 617 concrete REAL Fourier polynomial comparisons. All original
grid geometry and positive integer margin are discharged in Lean.
This is STILL CONDITIONAL and does not prove full BSD.
-/
namespace GPT6SignedBridge
open GPT6WitnessBridge GPT6CloseRankThree
open FearlessSquarefreeAnalytic FearlessGridWitness Finset
set_option maxRecDepth 20000
set_option maxHeartbeats 100000000

private theorem original_sum_integral_rational_identity :
    (∑ i ∈ Finset.range 617, GPT6WitnessBridge.witnessLower i) =
      (FearlessGridWitness.total:ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hh : (∑ i ∈ Finset.range 617,
      (GPT6WitnessBridge.witnessRow i).d) =
        FearlessGridWitness.total := by decide
  have hCast : (∑ i ∈ Finset.range 617,
      ((GPT6WitnessBridge.witnessRow i).d:ℝ)) =
        (FearlessGridWitness.total:ℝ) := by exact_mod_cast hh
  simp only [GPT6WitnessBridge.witnessLower]
  rw [← Finset.sum_div, hCast]

theorem E2605_BSD_of_original_grid_positive_no_far_error
    (hGZK : PublishedGZK2605)
    (hCell : ∀ i < 617, GPT6WitnessBridge.witnessLower i ≤
       GPT6CloseRankThree.panelLower
         GPT6CloseActualEuler.a
         (GPT6CloseActualEuler.selected 100000)
         (GPT6WitnessBridge.gridNode i) (GPT6WitnessBridge.gridNode (i+1))
         (1/10000)) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (W 2605).toAffine := by
  apply E2605_BSD_of_finite_cells_no_far_error hGZK
    GPT6WitnessBridge.gridNode GPT6WitnessBridge.witnessLower 617
    GPT6WitnessBridge.gridNode_monotone GPT6WitnessBridge.gridNode_start
    GPT6WitnessBridge.gridNode_end hCell
  have h := FearlessGridWitness.head_margin
  have hh : (FearlessGridWitness.S:ℝ)*500000 <
      (FearlessGridWitness.total:ℝ) := by exact_mod_cast h
  have hs : (0:ℝ)<(FearlessGridWitness.S:ℝ) := by
    norm_num [FearlessGridWitness.S]
  rw [original_sum_integral_rational_identity]
  apply (lt_div_iff₀ hs).mpr
  nlinarith

#print axioms E2605_BSD_of_original_grid_positive_no_far_error
end GPT6SignedBridge
