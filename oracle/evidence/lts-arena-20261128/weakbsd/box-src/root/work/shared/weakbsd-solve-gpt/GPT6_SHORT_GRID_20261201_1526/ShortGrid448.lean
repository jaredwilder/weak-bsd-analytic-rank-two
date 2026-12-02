import HeatPosThreeActual
import E2605OriginalWitnessReduction
import KernelStrikeGrid
/-!
PARTIAL ORIGINAL 617-CELL CERTIFICATE:
The FIRST 448 genuine original signed cells already have a true
strictly positive total, and their right endpoint satisfies C*t>=3.
The full infinite remaining Mellin log-cube integral is NONNEGATIVE,
rigorously, without numerical quadrature.
Hence actual E2605 rank-three weak BSD follows from ONLY FIRST 448
actual signed cell checks plus the explicit published unformalized GZK.
This is 169 fewer cells than prior strong 617-cell reduction and every
integer is taken from the ORIGINAL literal FearlessGridWitness rows.
-/
namespace GPT6ShortGrid
open GPT6WitnessBridge GPT6CloseRankThree
open FearlessSquarefreeAnalytic FearlessGridWitness Finset
set_option maxRecDepth 20000
set_option maxHeartbeats 100000000

theorem grid448_original_integer_endpoint :
    GPT6WitnessBridge.gridInt 448 =
      712651082796547442527487701928785695925 := by decide

theorem grid448_original_scaled_time :
    3 ≤ FearlessExplicit2605.C * GPT6WitnessBridge.gridNode 448 := by
  have hl := GPT6Audit.E2605_explicit_scale_bounds.1
  have hp : (0:ℝ) ≤ GPT6WitnessBridge.gridNode 448 := by
    have hm := GPT6WitnessBridge.gridNode_monotone (Nat.zero_le 448)
    rw [GPT6WitnessBridge.gridNode_start] at hm
    linarith
  have hnum : (3:ℝ) ≤
      (4263803/10000000000:ℝ) * GPT6WitnessBridge.gridNode 448 := by
    unfold GPT6WitnessBridge.gridNode
    rw [grid448_original_integer_endpoint]
    norm_num [FearlessGridWitness.S]
  have hmul := mul_le_mul_of_nonneg_right hl.le hp
  linarith

theorem original448_integer_witness_exact :
    (∑ i ∈ Finset.range 448, (GPT6WitnessBridge.witnessRow i).d) =
      48517085923348901711194769948621044762342 := by decide

theorem original448_real_witness_positive :
    0 < ∑ i ∈ Finset.range 448, GPT6WitnessBridge.witnessLower i := by
  have hh : (∑ i ∈ Finset.range 448,
      ((GPT6WitnessBridge.witnessRow i).d:ℝ)) =
      (48517085923348901711194769948621044762342:ℝ) := by
    exact_mod_cast original448_integer_witness_exact
  simp only [GPT6WitnessBridge.witnessLower]
  rw [← Finset.sum_div, hh]
  norm_num [FearlessGridWitness.S]

theorem E2605_of_short_grid_three
    (hGZK : PublishedGZK2605)
    (nodes : ℕ → ℝ) (lower : ℕ → ℝ) (N:ℕ)
    (hnodes : Monotone nodes) (hstart : nodes 0 = 1)
    (hEnd : 3≤FearlessExplicit2605.C*nodes N)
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
      actual_E2605_far_M3_nonnegative_of_ct_three (nodes N) hOne hEnd
  · exact hSum

theorem E2605_of_448_original_real_panels
    (hGZK : PublishedGZK2605)
    (hCell : ∀ i<448, GPT6WitnessBridge.witnessLower i ≤
      GPT6CloseRankThree.panelLower GPT6CloseActualEuler.a
        (GPT6CloseActualEuler.selected 100000)
        (GPT6WitnessBridge.gridNode i) (GPT6WitnessBridge.gridNode (i+1))
        (1/10000)) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (W 2605).toAffine := by
  exact E2605_of_short_grid_three
    hGZK GPT6WitnessBridge.gridNode GPT6WitnessBridge.witnessLower 448
    GPT6WitnessBridge.gridNode_monotone
    GPT6WitnessBridge.gridNode_start grid448_original_scaled_time
    hCell original448_real_witness_positive

#print axioms grid448_original_integer_endpoint
#print axioms grid448_original_scaled_time
#print axioms original448_integer_witness_exact
#print axioms original448_real_witness_positive
#print axioms E2605_of_short_grid_three
#print axioms E2605_of_448_original_real_panels
end GPT6ShortGrid
