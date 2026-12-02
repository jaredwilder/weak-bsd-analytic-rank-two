import PanelLogBase
import E2605SignedSupport
import SignedOriginalPanelCore
import RowsCertificate
import E2605OriginalWitnessReduction
/-! Core actual-E2605 row bridge: every original log+finite signed Fourier
receipt converts into an actual integral lower bound, no hidden hypotheses. -/
namespace GPT6RealPanelLog
open GPT6WitnessBridge GPT6CloseRankThree GPT6CloseGrid
open GPT6CloseActualEuler GPT6SignedBridge GPT6CM
open FearlessGridWitness FearlessSquarefreeAnalytic Finset
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem original_row_mem (i : ℕ) (hi : i < 617) :
    witnessRow i ∈ FearlessGridWitness.rows := by
  have hiRows : i < FearlessGridWitness.rows.length := by
    rw [GPT6WitnessBridge.rows_length]
    exact hi
  unfold witnessRow
  rw [List.getD_eq_getElem _ _ hiRows]
  exact List.getElem_mem hiRows

/-- The true original row and its originally recorded integer bounds
are valid at ANY of the 617 indices. -/
theorem original_row_valid (i : ℕ) (hi : i < 617) :
    FearlessGridWitness.valid (witnessRow i) :=
  GPT6Strike.E2605_witness_all_rows_valid _ (original_row_mem i hi)

/-- A single genuine signed positive-minus-negative Fourier inequality,
over the exact residual supported exponents, now PROVES the actual
original E2605 third-moment panel inequality.

The true real log comparisons, original row data, actual Fourier support,
scale, and panel interval geometry are discharged. -/
theorem original_panel_of_supported_signed_bound_with_log
    (i : ℕ) (hi : i < 617)
    (hLog : RowLogBounds i)
    (hSigned :
      (((witnessRow i).p-(witnessRow i).n:ℤ):ℝ)/
         (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 100000,
        GPT6SignedBridge.posPart a n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode (i+1)))^n) -
      (∑ n ∈ eligible 100000,
        GPT6SignedBridge.negPart a n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C (gridNode i))^n)) :
    witnessLower i ≤ panelLower a (selected 100000)
       (gridNode i) (gridNode (i+1)) (1/10000) := by
  have hv := original_row_valid i hi
  obtain ⟨hl,hu⟩ := hLog
  obtain ⟨ha,hb⟩ := GPT6WitnessBridge.gridNode_panels_exact i hi
  have hrow : witnessRow i = FearlessGridWitness.rows[i] := by
    unfold witnessRow
    rw [List.getD_eq_getElem _ _ (by
      rw [GPT6WitnessBridge.rows_length]
      exact hi)]
    rfl
  rw [← hrow] at ha hb
  have ht0 : 1 ≤ gridNode i := by
    rw [← GPT6WitnessBridge.gridNode_start]
    exact GPT6WitnessBridge.gridNode_monotone (Nat.zero_le i)
  have ht01 : gridNode i ≤ gridNode (i+1) :=
    GPT6WitnessBridge.gridNode_monotone (Nat.le_succ i)
  obtain ⟨hlogNN, _, hlogMono⟩ :=
    GPT6CloseGrid.log_cube_mono_on_interval
      (gridNode i) (gridNode i) (gridNode (i+1)) ht0 le_rfl ht01
  have hSignedFull :
      (((witnessRow i).p-(witnessRow i).n:ℤ):ℝ)/
         (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ selected 100000,
         lowerTerm a FearlessExplicit2605.C (gridNode i)
           (gridNode (i+1)) n) := by
    rw [GPT6CM.actual_E2605_original_grid_signed_sparse_support]
    exact hSigned
  change ((witnessRow i).d:ℝ)/(FearlessGridWitness.S:ℝ) ≤ _
  exact GPT6WitnessBridge.row_signed_real_fourier_bound_implies_actual_panel
      (witnessRow i) hv a (selected 100000) (gridNode i)
      (gridNode (i+1)) ha hb hl hu hlogNN hlogMono hSignedFull

#print axioms original_row_valid
#print axioms original_panel_of_supported_signed_bound_with_log
end GPT6RealPanelLog
