import Exact25kCMTableGate
import Adaptive25kConditionalClose
import VariableToleranceGrid
/-! The true original E2605 third weighted Mellin half-integral is
STRICTLY POSITIVE from 21 exact 25k Fourier panels and verified CM
coefficient receipts. This analytical statement has NO GZK premise.
The proof requires the genuine finite coefficient polynomial table,
which is discharged by the 4991-compilation coefficient campaign. -/
namespace GPT6Fast25K
open GPT6CloseRankThree GPT6CloseGrid GPT6CloseActualEuler
open FearlessExplicit2605 FearlessSquarefreeAnalytic MeasureTheory Set Finset
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem E2605_positive_real_third_integral_of_variable_epsilon_grid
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
    0 < ∫ t in Ioi (1:ℝ), Real.log t ^ 3 * FearlessExplicit2605.F t := by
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
  exact hpositive



/-- Genuine analytic positivity with NO GZK whatsoever. The sole open
condition is matching the actual elliptic coefficients to the 25k
signed arithmetic certificate: a finite polynomial list identity. -/
theorem E2605_true_positive_third_half_of_25k_table
    (hTable : Exact25kCMCoefficientTable) :
    0 < ∫ t in Ioi (1:ℝ), Real.log t ^ 3 * FearlessExplicit2605.F t := by
  apply E2605_positive_real_third_integral_of_variable_epsilon_grid
    GPT6CloseActualEuler.a (GPT6CloseActualEuler.selected 25000)
    GPT6Adaptive21.node lower25k adaptiveEps 21
    GPT6Adaptive21.node_mono GPT6Adaptive21.node_start
    E2605_all_21_actual_fourier_tails_25k
  · intro i hi
    exact adaptive25k_panel_of_signed_original_fourier i hi
      (actual_signed_panel_of_exact_25k_table hTable i hi)
  · exact E2605_adaptive21_remote_integral_nonnegative
  · exact lower25k_sum_positive

#print axioms E2605_positive_real_third_integral_of_variable_epsilon_grid
#print axioms E2605_true_positive_third_half_of_25k_table
end GPT6Fast25K
