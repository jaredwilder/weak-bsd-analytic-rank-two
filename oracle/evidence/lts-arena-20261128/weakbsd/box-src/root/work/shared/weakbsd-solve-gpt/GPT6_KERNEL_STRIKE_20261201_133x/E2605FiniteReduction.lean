import KernelStrikeGrid
import E2605FarTail
/-!
Lean-clean E2605 rank-three reduction: all infinite Fourier and remote
integral bounds DISCHARGED. Apart from the separately unformalized classical
Gross--Zagier--Kolyvagin implication, **only finitely many concrete real
cell inequalities** and a finite positive sum remain.
This is the most narrow full-curve certificate among the current shared
strongly-verified branches, not a proof of universal BSD or of GZK.
-/
namespace GPT6Strike
open GPT6CloseRankThree GPT6CloseActualEuler
open FearlessExplicit2605 MeasureTheory Set Finset

theorem E2605_BSD_of_finite_cells_only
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
    (hSum : 1 < ∑ i ∈ Finset.range N, lower i) :
    WeierstrassCurve.Affine.NumberField.WeakBSD
      (FearlessSquarefreeAnalytic.W 2605).toAffine := by
  apply E2605_grid_without_fourier_tail hGZK nodes lower N 1
    hnodes hstart hCell ?_ hSum
  exact E2605_far_integral_ge_neg_one (nodes N) hEnd

#print axioms E2605_BSD_of_finite_cells_only
end GPT6Strike
