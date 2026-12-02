import LogCubeReceipts
import Mathlib
/-!
FIRST ACTUAL NUMERICAL WITNESS NODE: grid t=51/50 is the upper
endpoint of FearlessGridWitness.cells0.head!.
Check the ORIGINAL huge 10^35 fixed-point log^3 upper bound
against the true logarithm, through the sharp arctanh polynomial
whose analytic soundness is kernel-proved. This is a genuine
one-node certificate, not all 618 nodes and not BSD.
-/
namespace GPT6WitnessBridge
open GPT6Strike Real Finset
set_option maxRecDepth 20000
set_option maxHeartbeats 100000000

private theorem first_poly_upper :
    upperLog ((51:ℝ)/50) 0 ≤
      (19802627296179713026029066885101:ℝ)/10^33 := by
  norm_num [upperLog, logPoly24, logZ, logError24Sharp,
    Finset.sum_range_succ, Finset.sum_range_zero]

private theorem first_cubed_rational :
    ((19802627296179713026029066885101:ℝ)/10^33)^3 ≤
      (776548242562052130918976605929:ℝ) /
         (FearlessGridWitness.S:ℝ) := by
  norm_num [FearlessGridWitness.S]

theorem E2605_first_upper_grid_logcube :
    (Real.log ((51:ℝ)/50))^3 ≤
      (776548242562052130918976605929:ℝ)/
      (FearlessGridWitness.S:ℝ) := by
  have hh := GPT6Strike.log_dyadic_24term_interval_sharp
     ((51:ℝ)/50) 0 (by norm_num) (by norm_num)
  have hlo : Real.log ((51:ℝ)/50) ≤ upperLog ((51:ℝ)/50) 0 := by
    exact hh.2
  have hlog0 : 0 ≤ Real.log ((51:ℝ)/50) := by
    apply Real.log_nonneg
    norm_num
  have hcube := pow_le_pow_left₀ hlog0 hlo 3
  exact hcube.trans (first_poly_upper |> fun h =>
    (pow_le_pow_left₀ (by
      have h := hlog0.trans hlo
      exact h) h 3).trans first_cubed_rational)

#print axioms E2605_first_upper_grid_logcube
end GPT6WitnessBridge
