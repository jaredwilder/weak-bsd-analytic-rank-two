import E2605SharpFar
import KernelStrikeGrid
/-!
Sharpen rank-3 E2605 finite-grid BSD kernel certificate:
the entire TRUE E2605 remote third-moment integral over t>=5000
is nonnegative (prior proof required t>=200000).
Any finite certificate with nodes starting at 1 and ending >=5000,
and true 100000-Euler-term signed lower bounds whose sum is >0,
proves E2605 weak BSD CONDITIONAL only on published GZK.
Does not discharge the finite positive/negative Fourier receipts or GZK.
-/
namespace GPT6SharpHeat
open GPT6CloseRankThree GPT6CloseActualEuler
open FearlessExplicit2605 MeasureTheory Set Finset

theorem E2605_BSD_of_finite_cells_ending_5000
    (hGZK : PublishedGZK2605)
    (nodes : ℕ → ℝ) (lower : ℕ → ℝ)
    (N : ℕ)
    (hnodes : Monotone nodes) (hstart : nodes 0 = 1)
    (hEnd : 5000 ≤ nodes N)
    (hCell : ∀ i < N, lower i ≤
       GPT6CloseRankThree.panelLower
         GPT6CloseActualEuler.a
         (GPT6CloseActualEuler.selected 100000)
         (nodes i) (nodes (i+1)) (1/10000))
    (hSum : 0 < ∑ i ∈ Finset.range N, lower i) :
    WeierstrassCurve.Affine.NumberField.WeakBSD
      (FearlessSquarefreeAnalytic.W 2605).toAffine := by
  apply GPT6Strike.E2605_grid_without_fourier_tail
    hGZK nodes lower N 0 hnodes hstart hCell
  · simpa only [GPT6CloseRankThree.integrand, neg_zero] using
      actual_E2605_third_remote_moment_nonnegative_from_5000 (nodes N) hEnd
  · exact hSum

#print axioms E2605_BSD_of_finite_cells_ending_5000
end GPT6SharpHeat
