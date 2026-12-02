import K5000TailAll128
import E2605FastSparseAllCutoffs
import VariablePanelCertificate
import ShortGrid448
import Coarse21BSD
/-!
SOLVE strongest LOW-CUTOFF actual E2605 rank-three weak BSD attack.
K5000, N=128. True analytic 5000-term Fourier tail is bounded on
EVERY point in EVERY cell by an independently proven rational block
certificate from the original real heat q endpoints. The 128-cell
variable-error signed log^3 moment integer witness has positive lower
sum and original geometry verified. Far infinite moment is nonnegative.

Exactly TWO honest missing leaves:
(A) the 128 signed polynomial inequalities for actual CM coefficient
    values (already possible in principle from peer K5000 coeff proofs),
(B) the published Gross--Zagier--Kolyvagin theorem not formalized
    anywhere in the pinned mathlib.

No unrestricted weak BSD, no admitted GZK axiom, no numerical oracle.
-/
namespace GPT6HardClose
open GPT6WitnessBridge GPT6CloseRankThree GPT6CloseGrid
open GPT6CloseActualEuler GPT6SignedBridge GPT6CM
open FearlessGridWitness FearlessSquarefreeAnalytic Finset
open GPT6FastHarness MeasureTheory Set
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem k5Index_under_617 (i:ℕ) (hi:i<128) :
    k5Index i < 617 := by
  have hh := k5Index_monotone (show i≤128 by omega)
  rw [k5Index_end] at hh
  omega

private theorem k5Index_next_positive (i:ℕ) :
    0 < k5Index (i+1) := by
  have hSucc : 1 ≤ i+1 := by omega
  have h := k5Index_monotone hSucc
  have h1 : k5Index 1 = 5 := by decide
  rw [h1] at h
  omega

private theorem k5Index_prev_under_617
    (i:ℕ) (hi:i<128) :
    k5Index (i+1)-1 < 617 := by
  have hh := k5Index_monotone (show i+1≤128 by omega)
  rw [k5Index_end] at hh
  omega

theorem k5_actual_panel_of_signed_5000
    (i:ℕ) (hi:i<128)
    (hSigned :
      (((k5Cell i).p-(k5Cell i).n:ℤ):ℝ)/
         (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
             (k5Node (i+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
             (k5Node i))^n)) :
    k5Lower i ≤
      GPT6CloseRankThree.panelLower a (selected 5000)
        (k5Node i) (k5Node (i+1))
        (k5Epsilon i) := by
  obtain ⟨ha,hb,hl,hu⟩ := k5Cell_original_geometry i hi
  have ht0 : k5Node i =
      ((k5Cell i).a:ℝ)/(FearlessGridWitness.S:ℝ) := by
    unfold k5Node GPT6WitnessBridge.gridNode
    exact congrArg (fun z:ℤ => (z:ℝ)/(FearlessGridWitness.S:ℝ))
      ha.symm
  have ht1 : k5Node (i+1) =
      ((k5Cell i).b:ℝ)/(FearlessGridWitness.S:ℝ) := by
    unfold k5Node GPT6WitnessBridge.gridNode
    exact congrArg (fun z:ℤ => (z:ℝ)/(FearlessGridWitness.S:ℝ))
      hb.symm
  have hlogLo :
      ((k5Cell i).l:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        Real.log (k5Node i)^3 := by
    have hh := (GPT6RealPanelLog.all_original_617_real_log_panels
      (k5Index i) (k5Index_under_617 i hi)).1
    change ((witnessRow (k5Index i)).l:ℝ)/
        (FearlessGridWitness.S:ℝ) ≤ Real.log (k5Node i)^3 at hh
    simpa only [hl] using hh
  have hlogHi :
      Real.log (k5Node (i+1))^3 ≤
        ((k5Cell i).u:ℝ)/(FearlessGridWitness.S:ℝ) := by
    have hh := (GPT6RealPanelLog.all_original_617_real_log_panels
      (k5Index (i+1)-1)
      (k5Index_prev_under_617 i hi)).2
    have hidx : k5Index (i+1)-1+1 = k5Index (i+1) := by
      have hp := k5Index_next_positive i
      omega
    rw [hidx] at hh
    change Real.log (k5Node (i+1))^3 ≤
      ((witnessRow (k5Index (i+1)-1)).u:ℝ)/
        (FearlessGridWitness.S:ℝ) at hh
    simpa only [hu] using hh
  have hn0 : (1:ℝ) ≤ k5Node i := by
    rw [←k5Node_start]
    exact k5Node_monotone (Nat.zero_le i)
  have hn01 : k5Node i ≤ k5Node (i+1) :=
    k5Node_monotone (Nat.le_succ i)
  obtain ⟨hlogNN, _, hlogMono⟩ :=
    GPT6CloseGrid.log_cube_mono_on_interval
      (k5Node i) (k5Node i) (k5Node (i+1))
      hn0 le_rfl hn01
  have hTrue :
      (((k5Cell i).p-(k5Cell i).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ selected 5000,
         lowerTerm a FearlessExplicit2605.C
           (k5Node i) (k5Node (i+1)) n) := by
    rw [E2605_signed_lower_fourier_fast_all_cutoffs]
    exact hSigned
  change ((k5Cell i).d:ℝ)/(FearlessGridWitness.S:ℝ) ≤ _
  exact row_signed_real_fourier_bound_implies_actual_panel_any_error
    (k5Cell i) (k5ErrorInt i) (k5Cell_error_valid i hi)
    a (selected 5000)
    (k5Node i) (k5Node (i+1))
    ht0 ht1 hlogLo hlogHi hlogNN hlogMono hTrue

private theorem k5_end_far_ct_three :
    3 ≤ FearlessExplicit2605.C * k5Node 128 := by
  have hnode : k5Node 128 = GPT6WitnessBridge.gridNode 448 := by
    change GPT6WitnessBridge.gridNode (k5Index 128) =
      GPT6WitnessBridge.gridNode 448
    rw [k5Index_end]
  rw [hnode]
  exact GPT6ShortGrid.grid448_original_scaled_time

/-- KERNEL CLEAN IF AND ONLY IF only the following TWO EXPLICIT
hypotheses are supplied: real 5000-term CM signed comparisons on all
128 intervals; published (still unformalized) rank-one GZK theorem. -/
theorem E2605_weakBSD_of_128_5000_true_CM_panels_and_GZK
    (hGZK : PublishedGZK2605)
    (hSigned : ∀ i<128,
      (((k5Cell i).p-(k5Cell i).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node (i+1)))^n) -
      (∑ n ∈ eligible 5000,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (k5Node i))^n)) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (W 2605).toAffine := by
  apply E2605_of_variable_panel_certificate hGZK
    a (fun _ => selected 5000) k5Epsilon
    k5Node k5Lower 128 0
    k5Node_monotone k5Node_start
  · intro i hi t ht
    exact true_actual_E2605_K5000_fourier_tail_all_128_panels
      i hi t ht
  · intro i hi
    exact k5_actual_panel_of_signed_5000 i hi (hSigned i hi)
  · have hOne : (1:ℝ) ≤ k5Node 128 := by
      rw [←k5Node_start]
      exact k5Node_monotone (Nat.zero_le 128)
    simpa only [neg_zero, GPT6CloseRankThree.integrand] using
      GPT6ShortGrid.actual_E2605_far_M3_nonnegative_of_ct_three
        (k5Node 128) hOne k5_end_far_ct_three
  · exact k5Margin_positive

#print axioms k5_actual_panel_of_signed_5000
#print axioms E2605_weakBSD_of_128_5000_true_CM_panels_and_GZK
end GPT6HardClose
