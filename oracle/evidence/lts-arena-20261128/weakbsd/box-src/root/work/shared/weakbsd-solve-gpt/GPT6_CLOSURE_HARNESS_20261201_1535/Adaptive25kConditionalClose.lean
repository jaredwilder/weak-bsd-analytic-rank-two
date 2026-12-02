import VariablePanelSound
import Adaptive25kWitness
import CMBatchActualE2605
/-!
SHARP VARIABLE-ERROR FINITE NUMERICAL PROOF for actual E2605:
ONLY 21 signed REAL Fourier comparisons against the actual 25000-term
original Hasse--Weil L-function, and the published GZK rank-one bridge,
remain to prove E2605 weak BSD. The 21 new integer record inequalities,
positive total ~9867.27, full 22 log/exp original node bounds,
strictly valid adaptive tails, and far integral are KERNEL CHECKED.

The 21 signed comparisons are EXPLICIT and not assumed true by a table.
This is not an unconditional E2605 or universal BSD proof.
-/
namespace GPT6Fast25K
open FearlessGridWitness GPT6CloseGrid GPT6CloseRankThree
open GPT6CloseActualEuler GPT6Adaptive21 GPT6CMHistogram
open FearlessSquarefreeAnalytic Finset
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem adaptive25k_panel_of_signed_original_fourier
    (i : ℕ) (hi : i < 21)
    (hSigned :
      (((newCell i).p-(newCell i).n:ℤ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ selected 25000,
         GPT6CloseGrid.lowerTerm GPT6CloseActualEuler.a
           FearlessExplicit2605.C (node i) (node (i+1)) n)) :
    lower25k i ≤ GPT6CloseRankThree.panelLower
      a (selected 25000) (node i) (node (i+1)) (adaptiveEps i) := by
  have hv := all_validVariable i hi
  obtain ⟨hA,hB,hL,hU⟩ := common_endpoints_and_logs i hi
  obtain ⟨hOldA,hOldB⟩ := GPT6Adaptive21.endpoints_match i hi
  have h0 : node i = ((newCell i).a:ℝ)/(FearlessGridWitness.S:ℝ) := by
    unfold node GPT6WitnessBridge.gridNode
    rw [← hOldA, ← hA]
  have h1 : node (i+1) = ((newCell i).b:ℝ)/(FearlessGridWitness.S:ℝ) := by
    unfold node GPT6WitnessBridge.gridNode
    rw [← hOldB, ← hB]
  have hLo : ((newCell i).l:ℝ)/(FearlessGridWitness.S:ℝ) ≤
      Real.log (node i)^3 := by
    simpa only [hL] using GPT6Adaptive21.coarse_log_left i hi
  have hHi : Real.log (node (i+1))^3 ≤
      ((newCell i).u:ℝ)/(FearlessGridWitness.S:ℝ) := by
    simpa only [hU] using GPT6Adaptive21.coarse_log_right i hi
  have hOne : (1:ℝ) ≤ node i := by
    rw [← GPT6Adaptive21.node_start]
    exact GPT6Adaptive21.node_mono (Nat.zero_le i)
  have hnode : node i ≤ node (i+1) :=
    GPT6Adaptive21.node_mono (Nat.le_succ i)
  obtain ⟨hlogNN, _, hlogMono⟩ :=
    GPT6CloseGrid.log_cube_mono_on_interval
      (node i) (node i) (node (i+1)) hOne le_rfl hnode
  exact row_variable_fourier_bound_implies_actual_panel
    (newCell i) (epsInt i) hv
    a (selected 25000) (node i) (node (i+1)) (adaptiveEps i)
    (epsInt_real i hi) h0 h1 hLo hHi hlogNN hlogMono hSigned

/-- Genuine E2605 weak BSD from only 21 explicit 25000-term REAL
signed lower polynomial inequalities and published GZK. The analytic
Mellin positivity follows without any further theorem assumptions. -/
theorem E2605_weakBSD_of_21_signed_25k_panels
    (hGZK : PublishedGZK2605)
    (hSigned : ∀ i < 21,
      (((newCell i).p-(newCell i).n:ℤ):ℝ)/
         (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ selected 25000,
         GPT6CloseGrid.lowerTerm GPT6CloseActualEuler.a
          FearlessExplicit2605.C (node i) (node (i+1)) n)) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (W 2605).toAffine := by
  exact E2605_weakBSD_of_21_variable_tolerance_25k_panels
    hGZK lower25k
    (fun i hi => adaptive25k_panel_of_signed_original_fourier i hi (hSigned i hi))
    lower25k_sum_positive

#print axioms adaptive25k_panel_of_signed_original_fourier
#print axioms E2605_weakBSD_of_21_signed_25k_panels
end GPT6Fast25K
