import CMHeatSmallThreshold
import ShortGrid448
/-!
SOLVE campaign: 383 ORIGINAL literal E2605 signed heat moment cells
suffice for rank-three weak BSD CONDITIONAL on (1) the published but
unformalized Gross--Zagier--Kolyvagin rank-one implication and
(2) 383 actual finite signed Fourier polynomial panel checks.

This proof cuts 234 out of 617 original panels (37.9%) without altering
the witness or approximating anything: original first-383 integer margin
is +5485.012677..., and a true infinite sign theorem proves all
remaining real heat-integral contributions at t>=gridNode 383
are NONNEGATIVE, because C*gridNode383>4/5.

No assertion of unconditional E2605 or unrestricted rational BSD.
-/
namespace GPT6ShortGrid
open GPT6WitnessBridge GPT6CloseRankThree
open FearlessSquarefreeAnalytic FearlessGridWitness Finset
set_option maxRecDepth 20000
set_option maxHeartbeats 100000000

theorem grid383_original_integer_endpoint :
    GPT6WitnessBridge.gridInt 383 =
      196727822438098020993405194950293896586 := by decide

theorem grid383_original_scaled_time :
    (4/5:ℝ) ≤ FearlessExplicit2605.C * GPT6WitnessBridge.gridNode 383 := by
  have hl := GPT6Audit.E2605_explicit_scale_bounds.1
  have hp : (0:ℝ) ≤ GPT6WitnessBridge.gridNode 383 := by
    have hm := GPT6WitnessBridge.gridNode_monotone (Nat.zero_le 383)
    rw [GPT6WitnessBridge.gridNode_start] at hm
    linarith
  have hnum : (4/5:ℝ) ≤
      (4263803/10000000000:ℝ) * GPT6WitnessBridge.gridNode 383 := by
    unfold GPT6WitnessBridge.gridNode
    rw [grid383_original_integer_endpoint]
    norm_num [FearlessGridWitness.S]
  have hmul := mul_le_mul_of_nonneg_right hl.le hp
  linarith

theorem original383_integer_witness_exact :
    (∑ i ∈ Finset.range 383, (GPT6WitnessBridge.witnessRow i).d) =
      548501267778910772252789298241208754536 := by decide

theorem original383_real_witness_positive :
    0 < ∑ i ∈ Finset.range 383, GPT6WitnessBridge.witnessLower i := by
  have hh : (∑ i ∈ Finset.range 383,
      ((GPT6WitnessBridge.witnessRow i).d:ℝ)) =
      (548501267778910772252789298241208754536:ℝ) := by
    exact_mod_cast original383_integer_witness_exact
  simp only [GPT6WitnessBridge.witnessLower]
  rw [← Finset.sum_div, hh]
  norm_num [FearlessGridWitness.S]

theorem E2605_of_short_grid_four_fifths
    (hGZK : PublishedGZK2605)
    (nodes : ℕ → ℝ) (lower : ℕ → ℝ) (N:ℕ)
    (hnodes : Monotone nodes) (hstart : nodes 0 = 1)
    (hEnd : (4/5:ℝ)≤FearlessExplicit2605.C*nodes N)
    (hCells : ∀ i<N, lower i ≤
      GPT6CloseRankThree.panelLower GPT6CloseActualEuler.a
        (GPT6CloseActualEuler.selected 100000)
        (nodes i) (nodes (i+1)) (1/10000))
    (hSum : 0 < ∑ i ∈ Finset.range N, lower i) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (W 2605).toAffine := by
  apply GPT6Strike.E2605_grid_without_fourier_tail
    hGZK nodes lower N 0 hnodes hstart hCells
  · have hOne : (1:ℝ)≤nodes N := by
      rw [←hstart]
      exact hnodes (Nat.zero_le N)
    simpa only [neg_zero, GPT6CloseRankThree.integrand] using
      actual_E2605_far_M3_nonnegative_of_ct_four_fifths (nodes N) hOne hEnd
  · exact hSum

theorem E2605_of_383_original_real_panels
    (hGZK : PublishedGZK2605)
    (hCell : ∀ i<383, GPT6WitnessBridge.witnessLower i ≤
      GPT6CloseRankThree.panelLower GPT6CloseActualEuler.a
        (GPT6CloseActualEuler.selected 100000)
        (GPT6WitnessBridge.gridNode i) (GPT6WitnessBridge.gridNode (i+1))
        (1/10000)) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (W 2605).toAffine := by
  exact E2605_of_short_grid_four_fifths
    hGZK GPT6WitnessBridge.gridNode GPT6WitnessBridge.witnessLower 383
    GPT6WitnessBridge.gridNode_monotone
    GPT6WitnessBridge.gridNode_start grid383_original_scaled_time
    hCell original383_real_witness_positive

#print axioms grid383_original_integer_endpoint
#print axioms grid383_original_scaled_time
#print axioms original383_integer_witness_exact
#print axioms original383_real_witness_positive
#print axioms E2605_of_short_grid_four_fifths
#print axioms E2605_of_383_original_real_panels
end GPT6ShortGrid
