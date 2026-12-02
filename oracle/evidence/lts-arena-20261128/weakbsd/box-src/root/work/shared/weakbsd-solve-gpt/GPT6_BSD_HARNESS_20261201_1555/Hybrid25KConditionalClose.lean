import VariablePanelCertificate
import HybridGrid25K
import HybridVariableCellsSound
import LinearTail25K
import E2605FastSparseAllCutoffs
import Coarse21BSD
/-!
SOLVE campaign: 25,000-term actual E2605 BSD certificate at
72 heterogeneous panels, merging prior GPT/Claude exact CM/Fricke,
our linear coefficient bound and variable-error integral theorem,
and peer's two-regime 25k infinite-tail theorem.

All grid integers, 72 geometries, 618 actual exp/log nodes,
and far integral positivity are unconditional Lean proofs.
ONLY missing leaves: 72 actual 25k signed Fourier endpoint
inequalities and the published GZK rank-one implication.
No unconditional E2605 or universal BSD is claimed.
-/
namespace GPT6FastHarness
open GPT6WitnessBridge GPT6CloseRankThree GPT6CloseGrid
open GPT6CloseActualEuler GPT6SignedBridge GPT6CM
open FearlessGridWitness FearlessSquarefreeAnalytic Finset
open MeasureTheory Set
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem index_under_617 (i:ℕ) (hi:i<72) :
    hybridIndex i < 617 := by
  have hh := hybridIndex_monotone (show i≤72 by omega)
  rw [hybridIndex_end] at hh
  omega

private theorem next_index_positive (i:ℕ) :
    0 < hybridIndex (i+1) := by
  have hSucc : 1 ≤ i+1 := by omega
  have h := hybridIndex_monotone hSucc
  have h1 : hybridIndex 1=1 := by decide
  rw [h1] at h
  omega

private theorem index_next_minus_one_under_617
    (i:ℕ) (hi:i<72) :
    hybridIndex (i+1)-1 < 617 := by
  have hh := hybridIndex_monotone (show i+1≤72 by omega)
  rw [hybridIndex_end] at hh
  omega

theorem hybrid25_actual_panel_of_signed
    (i:ℕ) (hi:i<72)
    (hSigned :
      (((hybridCell i).p-(hybridCell i).n:ℤ):ℝ)/
         (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 25000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
             (hybridNode (i+1)))^n) -
      (∑ n ∈ eligible 25000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
             (hybridNode i))^n)) :
    hybridLower i ≤
      GPT6CloseRankThree.panelLower a (selected 25000)
        (hybridNode i) (hybridNode (i+1))
        (hybridTailError i) := by
  obtain ⟨ha,hb,hl,hu⟩ := hybridCell_geometry i hi
  have ht0 : hybridNode i =
      ((hybridCell i).a:ℝ)/(FearlessGridWitness.S:ℝ) := by
    unfold hybridNode GPT6WitnessBridge.gridNode
    exact congrArg (fun z:ℤ => (z:ℝ)/(FearlessGridWitness.S:ℝ))
      ha.symm
  have ht1 : hybridNode (i+1) =
      ((hybridCell i).b:ℝ)/(FearlessGridWitness.S:ℝ) := by
    unfold hybridNode GPT6WitnessBridge.gridNode
    exact congrArg (fun z:ℤ => (z:ℝ)/(FearlessGridWitness.S:ℝ))
      hb.symm
  have hlogLo :
      ((hybridCell i).l:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        Real.log (hybridNode i)^3 := by
    have hh := (GPT6RealPanelLog.all_original_617_real_log_panels
      (hybridIndex i) (index_under_617 i hi)).1
    change ((witnessRow (hybridIndex i)).l:ℝ)/
        (FearlessGridWitness.S:ℝ) ≤ Real.log (hybridNode i)^3 at hh
    simpa only [hl] using hh
  have hlogHi :
      Real.log (hybridNode (i+1))^3 ≤
        ((hybridCell i).u:ℝ)/(FearlessGridWitness.S:ℝ) := by
    have hh := (GPT6RealPanelLog.all_original_617_real_log_panels
      (hybridIndex (i+1)-1)
      (index_next_minus_one_under_617 i hi)).2
    have hidx : hybridIndex (i+1)-1+1 = hybridIndex (i+1) := by
      have hp := next_index_positive i
      omega
    rw [hidx] at hh
    change Real.log (hybridNode (i+1))^3 ≤
      ((witnessRow (hybridIndex (i+1)-1)).u:ℝ)/
        (FearlessGridWitness.S:ℝ) at hh
    simpa only [hu] using hh
  have hn0 : (1:ℝ) ≤ hybridNode i := by
    rw [←hybridNode_start]
    exact hybridNode_mono (Nat.zero_le i)
  have hn01 : hybridNode i ≤ hybridNode (i+1) :=
    hybridNode_mono (Nat.le_succ i)
  obtain ⟨hlogNN, _, hlogMono⟩ :=
    GPT6CloseGrid.log_cube_mono_on_interval
      (hybridNode i) (hybridNode i) (hybridNode (i+1))
      hn0 le_rfl hn01
  have hTrue :
      (((hybridCell i).p-(hybridCell i).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ selected 25000,
         lowerTerm a FearlessExplicit2605.C
           (hybridNode i) (hybridNode (i+1)) n) := by
    rw [E2605_signed_lower_fourier_fast_all_cutoffs]
    exact hSigned
  change ((hybridCell i).d:ℝ)/(FearlessGridWitness.S:ℝ) ≤ _
  have hNew := row_signed_real_fourier_bound_implies_actual_panel_any_error
    (hybridCell i) (hybridErrorInt i)
    (hybrid_all_72_variable_error_cells_valid i hi)
    a (selected 25000)
    (hybridNode i) (hybridNode (i+1))
    ht0 ht1 hlogLo hlogHi hlogNN hlogMono hTrue
  rw [←hybrid_error_normalization i] at hNew
  exact hNew

theorem hybrid25_actual_Fourier_tail_for_each_panel
    (i:ℕ) (hi:i<72) (t:ℝ)
    (ht:t∈Ioc (hybridNode i) (hybridNode (i+1))) :
    |FearlessExplicit2605.F t -
      (∑ n ∈ selected 25000,
        approx a FearlessExplicit2605.C t n)|
        ≤ hybridTailError i := by
  by_cases hEarly : i<52
  · have hOne : (1:ℝ) ≤ hybridNode i := by
      rw [←hybridNode_start]
      exact hybridNode_mono (Nat.zero_le i)
    simpa only [hybridTailError, if_pos hEarly] using
      GPT6Fast25K.actual_E2605_tail_25k_from_one t
        (hOne.trans ht.1.le)
  · have h52 : 52 ≤ i := Nat.le_of_not_gt hEarly
    have hidx : 52≤hybridIndex i := by
      have hh := hybridIndex_monotone h52
      have hbase : hybridIndex 52 = 52 := by decide
      rw [hbase] at hh
      exact hh
    have hTime : GPT6Adaptive21.node 1 ≤ hybridNode i := by
      change GPT6WitnessBridge.gridNode (GPT6Adaptive21.idx 1) ≤
        GPT6WitnessBridge.gridNode (hybridIndex i)
      have hidx1 : GPT6Adaptive21.idx 1 = 52 := by decide
      rw [hidx1]
      exact GPT6WitnessBridge.gridNode_monotone hidx
    simpa only [hybridTailError, if_neg hEarly] using
      GPT6Fast25K.actual_E2605_tail_25k_after_second_node
        t (hTime.trans ht.1.le)

private theorem hybrid_end_at_three :
    3 ≤ FearlessExplicit2605.C * hybridNode 72 := by
  have heq : hybridNode 72 = GPT6Adaptive21.node 21 := by
    change GPT6WitnessBridge.gridNode (hybridIndex 72) =
      GPT6WitnessBridge.gridNode (GPT6Adaptive21.idx 21)
    rw [hybridIndex_end, GPT6Adaptive21.idx_end]
  rw [heq]
  exact GPT6Adaptive21.scaled_end_ge_three

/-- 25k-genuine-coefficient, 72-panel, 2-regime true integral endpoint.
Only the PUBLISHED GZK rank-one theorem and 72 explicit 25k Fourier
polynomial lower comparisons are not yet discharged in Lean. -/
theorem E2605_weakBSD_of_72_hybrid_25000_CM_receipts
    (hGZK : PublishedGZK2605)
    (hSigned : ∀ i<72,
      (((hybridCell i).p-(hybridCell i).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 25000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (hybridNode (i+1)))^n) -
      (∑ n ∈ eligible 25000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (hybridNode i))^n)) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (W 2605).toAffine := by
  apply E2605_of_variable_panel_certificate hGZK
    a (fun _ => selected 25000) hybridTailError
    hybridNode hybridLower 72 0
    hybridNode_mono hybridNode_start
  · intro i hi t ht
    exact hybrid25_actual_Fourier_tail_for_each_panel i hi t ht
  · intro i hi
    exact hybrid25_actual_panel_of_signed i hi (hSigned i hi)
  · have hOne : (1:ℝ) ≤ hybridNode 72 := by
      rw [←hybridNode_start]
      exact hybridNode_mono (Nat.zero_le 72)
    simpa only [neg_zero, GPT6CloseRankThree.integrand] using
      GPT6ShortGrid.actual_E2605_far_M3_nonnegative_of_ct_three
        (hybridNode 72) hOne hybrid_end_at_three
  · exact hybridMargin_positive

#print axioms hybrid25_actual_panel_of_signed
#print axioms hybrid25_actual_Fourier_tail_for_each_panel
#print axioms E2605_weakBSD_of_72_hybrid_25000_CM_receipts
end GPT6FastHarness
