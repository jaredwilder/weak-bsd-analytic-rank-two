import E2605Tail71679
import KernelStrikeGrid
/-!
SOLVE campaign: imports the existing genuine E2605 third-moment
finite integral kernel, substitutes the newly verified 71679-term
tail <=1e-4 (rather than 100000), and eliminates numerical far-tail
error when the entire remaining true heat integral is nonnegative.

UNPROVED PREMISES are exactly hGZK and the finite signed panel
bounds, not admitted as axioms or proved by numerical conjecture.
-/
namespace GPT6FastHarness
open GPT6CloseRankThree GPT6CloseActualEuler
open FearlessExplicit2605 MeasureTheory Set Finset

theorem E2605_integral_close_with_71679_term_tail
    (hGZK : PublishedGZK2605)
    (nodes : ℕ → ℝ) (lower : ℕ → ℝ) (N:ℕ)
    (hnodes : Monotone nodes) (hstart : nodes 0 = 1)
    (hCell : ∀ i<N, lower i ≤
      GPT6CloseRankThree.panelLower
        GPT6CloseActualEuler.a
        (GPT6CloseActualEuler.selected 71679)
        (nodes i) (nodes (i+1)) (1/10000))
    (hFar : 0 ≤ ∫ t in Ioi (nodes N), GPT6CloseRankThree.integrand t)
    (hMargin : 0 < ∑ i ∈ Finset.range N, lower i) :
    WeierstrassCurve.Affine.NumberField.WeakBSD
      (FearlessSquarefreeAnalytic.W 2605).toAffine := by
  apply GPT6CloseRankThree.E2605_of_finite_grid_certificate
    hGZK GPT6CloseActualEuler.a (GPT6CloseActualEuler.selected 71679)
    nodes lower N (1/10000) 0 hnodes hstart ?_ hCell ?_ hMargin
  · intro i hi t ht
    have hnode : (1:ℝ) ≤ nodes i := by
      rw [←hstart]
      exact hnodes (Nat.zero_le i)
    exact (actual_E2605_Fourier_tail_only_71679 t
      (hnode.trans ht.1.le))
  · simpa only [neg_zero] using hFar

#print axioms E2605_integral_close_with_71679_term_tail
end GPT6FastHarness
