import GridWholeCertificate
import LinearTail25K
import ShortGrid448
import E2605OneDimConditionalClose
/-!
PROOF ENGINE: certified per-panel Fourier error eps(i), replacing
previous ONE global epsilon. In the first interval near t=1, log(t)^3
is small and 10000 of absolute Fourier error is tolerable; beyond the
second original node the kernel-checked 25k coefficient tail is <1e-4.
This theorem is mathematically exact for arbitrary real eps panels and
arbitrary finite S. The only remaining assumptions are the actual
per-panel lower receipt and the published GZK implication; NO numerical
coefficient table is assumed in the generic engine.
-/
namespace GPT6Fast25K
open GPT6CloseRankThree GPT6CloseGrid GPT6CloseActualEuler
open FearlessExplicit2605 FearlessSquarefreeAnalytic MeasureTheory Set Finset
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

/-- General adaptive-error finite-grid Mellin certificate for real
E2605. Every interval may have its *own* rigorously proved Fourier
approximation error epsilon(i). -/
theorem E2605_BSD_of_variable_epsilon_grid
    (hGZK : PublishedGZK2605)
    (a : ℕ → ℤ) (S : Finset ℕ)
    (nodes lower eps : ℕ → ℝ) (N : ℕ)
    (hnodes : Monotone nodes) (hstart : nodes 0 = 1)
    (htail : ∀ i < N, ∀ t ∈ Ioc (nodes i) (nodes (i+1)),
       |FearlessExplicit2605.F t -
          (∑ n ∈ S, approx a FearlessExplicit2605.C t n)| ≤ eps i)
    (hlower : ∀ i < N, lower i ≤
       GPT6CloseRankThree.panelLower a S (nodes i) (nodes (i+1)) (eps i))
    (hfar : 0 ≤ ∫ t in Ioi (nodes N), GPT6CloseRankThree.integrand t)
    (hstrict : 0 < ∑ i ∈ Finset.range N, lower i) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (W 2605).toAffine := by
  have hinter : IntegrableOn GPT6CloseRankThree.integrand (Ioi (1:ℝ)) := by
    change IntegrableOn (fun t:ℝ => Real.log t ^ 3 * FearlessExplicit2605.F t) (Ioi (1:ℝ))
    exact (FearlessExplicitClose.moment_integrable 3).mono_set (Ioi_subset_Ioi (by norm_num))
  have hcell : ∀ i < N, lower i ≤
      ∫ t in Ioc (nodes i) (nodes (i+1)), GPT6CloseRankThree.integrand t := by
    intro i hi
    have h1 : (1:ℝ) ≤ nodes i := by
      rw [← hstart]
      exact hnodes (Nat.zero_le i)
    have h2 : nodes i ≤ nodes (i+1) := hnodes (Nat.le_succ i)
    have hint : IntegrableOn GPT6CloseRankThree.integrand
        (Ioc (nodes i) (nodes (i+1))) := by
      exact hinter.mono_set (fun t ht => by
        change 1 < t
        exact lt_of_le_of_lt h1 ht.1)
    calc
      lower i ≤ panelLower a S (nodes i) (nodes (i+1)) (eps i) := hlower i hi
      _ ≤ ∫ t in Ioc (nodes i) (nodes (i+1)), GPT6CloseRankThree.integrand t := by
        exact lower_cell_of_signed_fourier_tail a S FearlessExplicit2605.F
          FearlessExplicit2605.C (nodes i) (nodes (i+1)) (eps i)
          FearlessExplicit2605.Cpos.le h1 h2 hint (htail i hi)
  have htotal := FearlessMomentGrid.full_lower GPT6CloseRankThree.integrand
       nodes lower N 0 hnodes hstart hinter hcell (by simpa using hfar)
  have hpositive : 0 < ∫ t in Ioi (1:ℝ), GPT6CloseRankThree.integrand t := by
    linarith
  exact E2605_BSD_of_gzk_and_positive_half_two_inputs hGZK hpositive

/-- The TRUE first-25000 E2605 heat Fourier tail with adaptive tolerance:
    10000 on the first interval, and 1e-4 on the remaining 20.
    All 21 of these estimates are now theorems; no numeric hypotheses. -/
noncomputable def adaptiveEps (i : ℕ) : ℝ := if i=0 then 10000 else 1/10000

theorem E2605_all_21_actual_fourier_tails_25k :
    ∀ i < 21, ∀ t ∈ Ioc (GPT6Adaptive21.node i) (GPT6Adaptive21.node (i+1)),
      |FearlessExplicit2605.F t -
        (∑ n ∈ GPT6CloseActualEuler.selected 25000,
          GPT6CloseGrid.approx GPT6CloseActualEuler.a FearlessExplicit2605.C t n)|
           ≤ adaptiveEps i := by
  intro i hi t ht
  by_cases h0 : i=0
  · subst i
    simp only [adaptiveEps, if_pos rfl]
    have h1 : (1:ℝ) ≤ t := by
      have hh := ht.1
      rw [GPT6Adaptive21.node_start] at hh
      linarith
    exact actual_E2605_tail_25k_from_one t h1
  · have hnode : GPT6Adaptive21.node 1 ≤ GPT6Adaptive21.node i := by
      exact GPT6Adaptive21.node_mono (by omega)
    have ht1 : GPT6Adaptive21.node 1 ≤ t :=
      le_trans hnode (le_of_lt ht.1)
    simpa only [adaptiveEps, if_neg h0] using
      actual_E2605_tail_25k_after_second_node t ht1

/-- The far tail remains nonnegative at the original 21-cell endpoint
Ct >=3; no far-interval numeric hypothesis. -/
theorem E2605_adaptive21_remote_integral_nonnegative :
    0 ≤ ∫ t in Ioi (GPT6Adaptive21.node 21),
      GPT6CloseRankThree.integrand t := by
  have hOne : (1:ℝ) ≤ GPT6Adaptive21.node 21 := by
    rw [← GPT6Adaptive21.node_start]
    exact GPT6Adaptive21.node_mono (Nat.zero_le 21)
  simpa only [GPT6CloseRankThree.integrand] using
    GPT6ShortGrid.actual_E2605_far_M3_nonnegative_of_ct_three
      (GPT6Adaptive21.node 21) hOne
      GPT6Adaptive21.scaled_end_ge_three

/-- COMPLETE 25K analytic/remote-error closure. The only remaining input
for this E2605 endpoint is 21 actual interval inequalities + GZK. -/
theorem E2605_weakBSD_of_21_variable_tolerance_25k_panels
    (hGZK : PublishedGZK2605)
    (lower : ℕ → ℝ)
    (hCells : ∀ i < 21, lower i ≤ GPT6CloseRankThree.panelLower
       GPT6CloseActualEuler.a (GPT6CloseActualEuler.selected 25000)
       (GPT6Adaptive21.node i) (GPT6Adaptive21.node (i+1))
       (adaptiveEps i))
    (hPos : 0 < ∑ i ∈ Finset.range 21, lower i) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (W 2605).toAffine := by
  exact E2605_BSD_of_variable_epsilon_grid hGZK
    GPT6CloseActualEuler.a (GPT6CloseActualEuler.selected 25000)
    GPT6Adaptive21.node lower adaptiveEps 21
    GPT6Adaptive21.node_mono GPT6Adaptive21.node_start
    E2605_all_21_actual_fourier_tails_25k hCells
    E2605_adaptive21_remote_integral_nonnegative hPos

#print axioms E2605_BSD_of_variable_epsilon_grid
#print axioms E2605_all_21_actual_fourier_tails_25k
#print axioms E2605_adaptive21_remote_integral_nonnegative
#print axioms E2605_weakBSD_of_21_variable_tolerance_25k_panels
end GPT6Fast25K
