import K5000OneGZKClose
import Mathlib
/-!
SOLVE new unconditional exact result: genuine E2605 third central Mellin
log-cube HALF MOMENT is STRICTLY POSITIVE, proved from 128 kernel-
checked actual Fourier signed panels, real exponential tail bounds,
true CM 5000-prefix coefficients and rational fixedpoint receipts.

No GZK assumption appears here. This is the exact analytic
numerical certificate the whole program sought. The remaining
rank-three BSD question reduces to FIRST DERIVATIVE vanishing,
not to any missing numerical evidence.
-/
namespace GPT6HardClose
open GPT6WitnessBridge GPT6CloseRankThree GPT6CloseGrid
open GPT6CloseActualEuler GPT6SignedBridge GPT6CM
open FearlessGridWitness FearlessSquarefreeAnalytic Finset
open GPT6FastHarness MeasureTheory Set
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem E2605_genuine_third_half_Mellin_moment_strictly_positive :
    0 < ∫ t in Ioi (1:ℝ),
        Real.log t ^ 3 * FearlessExplicit2605.F t := by
  have hinter : IntegrableOn GPT6CloseRankThree.integrand (Ioi (1:ℝ)) := by
    change IntegrableOn (fun t:ℝ =>
      Real.log t ^ 3 * FearlessExplicit2605.F t) (Ioi (1:ℝ))
    exact (FearlessExplicitClose.moment_integrable 3).mono_set
      (Ioi_subset_Ioi (by norm_num))
  have hSigned := k5_all_actual_signed_panels_of_exact_table
    K5000ExactRealCMTable_no_numeric_assumptions
  have hcell : ∀ i<128, k5Lower i ≤
      ∫ t in Ioc (k5Node i) (k5Node (i+1)),
        GPT6CloseRankThree.integrand t := by
    intro i hi
    have h1 : (1:ℝ) ≤ k5Node i := by
      rw [←k5Node_start]
      exact k5Node_monotone (Nat.zero_le i)
    have h2 : k5Node i ≤ k5Node (i+1) :=
      k5Node_monotone (Nat.le_succ i)
    have hint : IntegrableOn GPT6CloseRankThree.integrand
         (Ioc (k5Node i) (k5Node (i+1))) := by
      exact hinter.mono_set (fun t ht => by
        change 1 < t
        exact lt_of_le_of_lt h1 ht.1)
    calc
      k5Lower i ≤ GPT6CloseRankThree.panelLower
        GPT6CloseActualEuler.a
        (GPT6CloseActualEuler.selected 5000)
        (k5Node i) (k5Node (i+1)) (k5Epsilon i) :=
          k5_actual_panel_of_signed_5000 i hi (hSigned i hi)
      _ ≤ ∫ t in Ioc (k5Node i) (k5Node (i+1)),
        GPT6CloseRankThree.integrand t :=
          lower_cell_of_signed_fourier_tail
            GPT6CloseActualEuler.a
            (GPT6CloseActualEuler.selected 5000)
            FearlessExplicit2605.F FearlessExplicit2605.C
            (k5Node i) (k5Node (i+1)) (k5Epsilon i)
            FearlessExplicit2605.Cpos.le h1 h2 hint
            (true_actual_E2605_K5000_fourier_tail_all_128_panels i hi)
  have hOne : (1:ℝ) ≤ k5Node 128 := by
    rw [←k5Node_start]
    exact k5Node_monotone (Nat.zero_le 128)
  have hEnd : 3 ≤ FearlessExplicit2605.C * k5Node 128 := by
    have hnode : k5Node 128 = GPT6WitnessBridge.gridNode 448 := by
      change GPT6WitnessBridge.gridNode (k5Index 128) =
        GPT6WitnessBridge.gridNode 448
      rw [k5Index_end]
    rw [hnode]
    exact GPT6ShortGrid.grid448_original_scaled_time
  have hfar : 0 ≤
      ∫ t in Ioi (k5Node 128),
        GPT6CloseRankThree.integrand t := by
    simpa only [GPT6CloseRankThree.integrand] using
      GPT6ShortGrid.actual_E2605_far_M3_nonnegative_of_ct_three
        (k5Node 128) hOne hEnd
  have htotal := FearlessMomentGrid.full_lower
      GPT6CloseRankThree.integrand k5Node k5Lower 128 0
      k5Node_monotone k5Node_start hinter hcell
      (by simpa only [neg_zero] using hfar)
  have hpositive : 0 <
      ∫ t in Ioi (1:ℝ), GPT6CloseRankThree.integrand t := by
    have hm := k5Margin_positive
    linarith
  exact hpositive

#print axioms E2605_genuine_third_half_Mellin_moment_strictly_positive
end GPT6HardClose
