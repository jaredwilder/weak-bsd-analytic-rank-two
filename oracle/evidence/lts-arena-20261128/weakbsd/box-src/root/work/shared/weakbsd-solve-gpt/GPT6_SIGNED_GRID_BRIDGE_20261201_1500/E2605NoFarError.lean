import E2605FarMomentNonnegative
import KernelStrikeGrid
/-!
Sharpen rank-3 E2605 finite-grid BSD kernel certificate:
by proving that the entire actual heat function is positive for
t>=200000, the previously required remote-integral error allowance R=1
can be replaced with exact R=0. Only finite cell positive sum + GZK
remain, no numerical tail integral or approximation.
-/
namespace GPT6SignedBridge
open GPT6CloseRankThree GPT6CloseActualEuler
open FearlessExplicit2605 MeasureTheory Set Finset

theorem E2605_BSD_of_finite_cells_no_far_error
    (hGZK : PublishedGZK2605)
    (nodes : ℕ → ℝ) (lower : ℕ → ℝ)
    (N : ℕ)
    (hnodes : Monotone nodes) (hstart : nodes 0 = 1)
    (hEnd : 200000 ≤ nodes N)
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
      E2605_far_integral_nonnegative (nodes N) hEnd
  · exact hSum

#print axioms E2605_BSD_of_finite_cells_no_far_error
end GPT6SignedBridge
