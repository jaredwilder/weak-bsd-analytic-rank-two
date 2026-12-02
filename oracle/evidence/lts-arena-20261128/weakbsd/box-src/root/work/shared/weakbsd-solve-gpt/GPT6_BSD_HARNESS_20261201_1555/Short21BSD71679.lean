import FastGrid71679
import E2605FastSparseAllCutoffs
import Coarse21BSD
import ShortGrid448
/-!
SOLVE campaign: 21-panel *actual E2605* BSD implication,
but now with only 71679 genuine E2605 L-function coefficients,
the rigorously certified 1e-4 infinite-tail bound, 21 integer-valid
adaptive real grid cells, real log/exponential original node bounds,
and true infinite remote integral positivity.

Only two HONEST hypotheses: unformalized published GZK and
21 explicit signed true Fourier polynomial inequalities with the
one-dimensional integer CM coefficient formula. Kernel rejects any
unsolved hypothesis or admitted numerical oracle. No full BSD claim.
-/
namespace GPT6FastHarness
open GPT6WitnessBridge GPT6CloseRankThree GPT6CloseGrid
open GPT6CloseActualEuler GPT6SignedBridge GPT6CM
open FearlessGridWitness FearlessSquarefreeAnalytic Finset
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

noncomputable def shortLower (i:ℕ) : ℝ :=
  ((shortCell i).d:ℝ)/(FearlessGridWitness.S:ℝ)

theorem short21_margin_positive :
    0 < ∑ k ∈ Finset.range 21, shortLower k := by
  have hh : (∑ k ∈ Finset.range 21, ((shortCell k).d:ℝ)) =
      ((∑ k ∈ Finset.range 21, (shortCell k).d):ℝ) := by
    exact_mod_cast (rfl :
      (∑ k ∈ Finset.range 21, (shortCell k).d) =
       ∑ k ∈ Finset.range 21, (shortCell k).d)
  simp only [shortLower]
  rw [←Finset.sum_div, hh]
  exact div_pos (by exact_mod_cast shortCells_positive)
    (by norm_num [FearlessGridWitness.S])

theorem short21_actual_panel_of_signed_71679
    (k:ℕ) (hk:k<21)
    (hSigned :
      (((shortCell k).p-(shortCell k).n:ℤ):ℝ)/
         (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 71679,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
             (GPT6Adaptive21.node (k+1)))^n) -
      (∑ n ∈ eligible 71679,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
             (GPT6Adaptive21.node k))^n)) :
    shortLower k ≤
      GPT6CloseRankThree.panelLower a (selected 71679)
        (GPT6Adaptive21.node k) (GPT6Adaptive21.node (k+1))
        (1/10000) := by
  obtain ⟨ha,hb,hl,hu⟩ :=
    shortCell_endpoints_and_logs_same k hk
  have hOrig := GPT6Adaptive21.endpoints_match k hk
  have haEq : (shortCell k).a = GPT6WitnessBridge.gridInt
          (GPT6Adaptive21.idx k) := ha.trans hOrig.1
  have hbEq : (shortCell k).b = GPT6WitnessBridge.gridInt
          (GPT6Adaptive21.idx (k+1)) := hb.trans hOrig.2
  have ht0 : GPT6Adaptive21.node k =
      ((shortCell k).a:ℝ)/(FearlessGridWitness.S:ℝ) := by
    unfold GPT6Adaptive21.node GPT6WitnessBridge.gridNode
    exact congrArg (fun z:ℤ => (z:ℝ)/(FearlessGridWitness.S:ℝ))
      haEq.symm
  have ht1 : GPT6Adaptive21.node (k+1) =
      ((shortCell k).b:ℝ)/(FearlessGridWitness.S:ℝ) := by
    unfold GPT6Adaptive21.node GPT6WitnessBridge.gridNode
    exact congrArg (fun z:ℤ => (z:ℝ)/(FearlessGridWitness.S:ℝ))
      hbEq.symm
  have hlogLo :
      ((shortCell k).l:ℝ)/(FearlessGridWitness.S:ℝ) ≤
        Real.log (GPT6Adaptive21.node k)^3 := by
    simpa only [hl] using GPT6Adaptive21.coarse_log_left k hk
  have hlogHi :
      Real.log (GPT6Adaptive21.node (k+1))^3 ≤
        ((shortCell k).u:ℝ)/(FearlessGridWitness.S:ℝ) := by
    simpa only [hu] using GPT6Adaptive21.coarse_log_right k hk
  have hn0 : (1:ℝ) ≤ GPT6Adaptive21.node k := by
    rw [←GPT6Adaptive21.node_start]
    exact GPT6Adaptive21.node_mono (Nat.zero_le k)
  have hn01 : GPT6Adaptive21.node k ≤ GPT6Adaptive21.node (k+1) :=
    GPT6Adaptive21.node_mono (Nat.le_succ k)
  obtain ⟨hlogNN, _, hlogMono⟩ :=
    GPT6CloseGrid.log_cube_mono_on_interval
      (GPT6Adaptive21.node k)
      (GPT6Adaptive21.node k)
      (GPT6Adaptive21.node (k+1)) hn0 le_rfl hn01
  have hTrue :
      (((shortCell k).p-(shortCell k).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ selected 71679,
         lowerTerm a FearlessExplicit2605.C
           (GPT6Adaptive21.node k)
           (GPT6Adaptive21.node (k+1)) n) := by
    rw [E2605_signed_lower_fourier_fast_all_cutoffs]
    exact hSigned
  change ((shortCell k).d:ℝ)/(FearlessGridWitness.S:ℝ) ≤ _
  exact GPT6WitnessBridge.row_signed_real_fourier_bound_implies_actual_panel
    (shortCell k) (shortCell_valid k hk)
    a (selected 71679)
    (GPT6Adaptive21.node k) (GPT6Adaptive21.node (k+1))
    ht0 ht1 hlogLo hlogHi hlogNN hlogMono hTrue

/-- Only GZK and 21 finite TRUE signed coefficient checks remain.
All real analytic and integer scaffold, 71679 cutoff and far tail,
are kernel-dispatched. -/
theorem E2605_weakBSD_of_21_short_71679_CM_certificates
    (hGZK : PublishedGZK2605)
    (hNumeric : ∀k<21,
      (((shortCell k).p-(shortCell k).n:ℤ):ℝ)/
        (FearlessGridWitness.S:ℝ) ≤
      (∑ n ∈ eligible 71679,
        GPT6SignedBridge.posPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (GPT6Adaptive21.node (k+1)))^n) -
      (∑ n ∈ eligible 71679,
        GPT6SignedBridge.negPart GPT6FastE2605.fastE2605Coeff1D n *
          (FearlessSeriesBracket.q FearlessExplicit2605.C
            (GPT6Adaptive21.node k))^n)) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (W 2605).toAffine := by
  apply E2605_integral_close_with_71679_term_tail
    hGZK GPT6Adaptive21.node shortLower 21
    GPT6Adaptive21.node_mono GPT6Adaptive21.node_start
  · intro k hk
    exact short21_actual_panel_of_signed_71679 k hk (hNumeric k hk)
  · have hOne : (1:ℝ) ≤ GPT6Adaptive21.node 21 := by
      rw [←GPT6Adaptive21.node_start]
      exact GPT6Adaptive21.node_mono (Nat.zero_le 21)
    simpa only [GPT6CloseRankThree.integrand] using
      GPT6ShortGrid.actual_E2605_far_M3_nonnegative_of_ct_three
        (GPT6Adaptive21.node 21) hOne
        GPT6Adaptive21.scaled_end_ge_three
  · exact short21_margin_positive

#print axioms short21_margin_positive
#print axioms short21_actual_panel_of_signed_71679
#print axioms E2605_weakBSD_of_21_short_71679_CM_certificates
end GPT6FastHarness
