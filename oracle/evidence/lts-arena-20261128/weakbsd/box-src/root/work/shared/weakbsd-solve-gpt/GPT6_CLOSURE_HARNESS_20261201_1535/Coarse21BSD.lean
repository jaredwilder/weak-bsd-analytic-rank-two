import CoarseWitness21
import E2605OneDimConditionalClose
import ShortGrid448
/-! True original E2605 21-segment Fourier/moment bridge.
The original exp/log and coefficient identities are proven by Lean;
21 still-unproved explicit finite signed inequalities remain premises. -/
namespace GPT6Adaptive21
open FearlessGridWitness GPT6CloseGrid GPT6CloseActualEuler
open GPT6WitnessBridge GPT6CM GPT6SignedBridge GPT6CloseRankThree FearlessSquarefreeAnalytic Finset
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem index_next_pos (k : ℕ) (hk : k < 21) :
    0 < idx (k+1) := by
  interval_cases k <;> decide

theorem coarse_log_left (k : ℕ) (hk : k < 21) :
    ((cell k).l:ℝ)/(FearlessGridWitness.S:ℝ) ≤ Real.log (node k)^3 := by
  have hidx := (indices_in_original k hk).1
  have h := (GPT6RealPanelLog.all_original_617_real_log_panels (idx k) hidx).1
  have hfields := (log_indices_match k hk).1
  simpa only [hfields, node] using h

theorem coarse_log_right (k : ℕ) (hk : k < 21) :
    Real.log (node (k+1))^3 ≤
      ((cell k).u:ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hidx := (indices_in_original k hk).2
  have h := (GPT6RealPanelLog.all_original_617_real_log_panels
    (idx (k+1)-1) hidx).2
  have hfields := (log_indices_match k hk).2
  have hpos : idx (k+1)-1+1 = idx (k+1) := by
    have := index_next_pos k hk
    omega
  simpa only [hpos, hfields, node] using h

private theorem coarse_t0 (k : ℕ) (hk : k < 21) :
    node k = ((cell k).a:ℝ)/(FearlessGridWitness.S:ℝ) := by
  have ha := (endpoints_match k hk).1
  unfold node gridNode
  rw [←ha]

private theorem coarse_t1 (k : ℕ) (hk : k < 21) :
    node (k+1) = ((cell k).b:ℝ)/(FearlessGridWitness.S:ℝ) := by
  have hb := (endpoints_match k hk).2
  unfold node gridNode
  rw [←hb]

theorem coarse_panel_of_signed_1D_certificate
    (k : ℕ) (hk : k < 21)
    (hSigned :
      (((cell k).p-(cell k).n:ℤ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 100000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C (node (k+1)))^n) -
      (∑ n ∈ eligible 100000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C (node k))^n)) :
    lower k ≤ GPT6CloseRankThree.panelLower
      a (selected 100000) (node k) (node (k+1)) (1/10000) := by
  have hv := cell_valid k hk
  have h0 := coarse_t0 k hk
  have h1 := coarse_t1 k hk
  have hl := coarse_log_left k hk
  have hu := coarse_log_right k hk
  have hOne : 1 ≤ node k := by
    rw [← node_start]
    exact node_mono (Nat.zero_le k)
  have hnode : node k ≤ node (k+1) := node_mono (Nat.le_succ k)
  obtain ⟨hlogNN, _, hlogMono⟩ :=
    GPT6CloseGrid.log_cube_mono_on_interval
      (node k) (node k) (node (k+1)) hOne le_rfl hnode
  have hTrue :
      (((cell k).p-(cell k).n:ℤ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ selected 100000,
         lowerTerm a FearlessExplicit2605.C (node k) (node (k+1)) n) := by
    rw [GPT6CM.actual_E2605_lower_fourier_support_signed]
    rw [GPT6CM.E2605_true_supported_positive_fast1D,
        GPT6CM.E2605_true_supported_negative_fast1D]
    exact hSigned
  change ((cell k).d:ℝ)/(FearlessGridWitness.S:ℝ) ≤ _
  exact GPT6WitnessBridge.row_signed_real_fourier_bound_implies_actual_panel
      (cell k) hv a (selected 100000) (node k) (node (k+1))
      h0 h1 hl hu hlogNN hlogMono hTrue

/-- The outstanding numerical work is ONLY 21 explicit inequalities
using one-dimensional EXACT CM coefficient arithmetic at 22 original
real q endpoints. The published GZK premise remains explicit.
No universal BSD claim is made. -/
theorem E2605_weakBSD_of_21_adaptive_1D_certificates
    (hGZK : PublishedGZK2605)
    (hNumeric : ∀ k < 21,
      (((cell k).p-(cell k).n:ℤ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 100000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C (node (k+1)))^n) -
      (∑ n ∈ eligible 100000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C (node k))^n)) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (W 2605).toAffine := by
  apply GPT6ShortGrid.E2605_of_short_grid_three hGZK
    node lower 21 node_mono node_start scaled_end_ge_three
  · intro k hk
    exact coarse_panel_of_signed_1D_certificate k hk (hNumeric k hk)
  · exact lower_sum_positive

#print axioms coarse_log_left
#print axioms coarse_log_right
#print axioms coarse_panel_of_signed_1D_certificate
#print axioms E2605_weakBSD_of_21_adaptive_1D_certificates
end GPT6Adaptive21
