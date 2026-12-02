import UniformE2605Tail
import GridWholeCertificate
/-!
Connection to other agents' finite cell/kernel integration harness.
This specialized theorem entirely DISCHARGES their previously unproved uniform
Fourier-tail hypothesis (over all panels) for actual E2605 using the
independently proven rational 1/10000 truncation theorem. Leaves only:
(a) published GZK premise, (b) finite panel arithmetic (c) far-integral
bound (d) positive sum. No arbitrary coefficient oracle or external numerics.
-/
namespace GPT6Strike
open GPT6CloseRankThree GPT6CloseActualEuler
open FearlessExplicit2605 MeasureTheory Set Finset

theorem E2605_grid_without_fourier_tail
    (hGZK : PublishedGZK2605)
    (nodes : ℕ → ℝ) (lower : ℕ → ℝ)
    (N : ℕ) (R : ℝ)
    (hnodes : Monotone nodes) (hstart : nodes 0 = 1)
    (hlower : ∀ i < N, lower i ≤
       GPT6CloseRankThree.panelLower
         GPT6CloseActualEuler.a
         (GPT6CloseActualEuler.selected 100000)
         (nodes i) (nodes (i+1)) (1/10000))
    (hfar : -R ≤ ∫ t in Ioi (nodes N), GPT6CloseRankThree.integrand t)
    (hstrict : R < ∑ i ∈ Finset.range N, lower i) :
    WeierstrassCurve.Affine.NumberField.WeakBSD
      (FearlessSquarefreeAnalytic.W 2605).toAffine := by
  apply GPT6CloseRankThree.E2605_of_finite_grid_certificate
    hGZK GPT6CloseActualEuler.a (GPT6CloseActualEuler.selected 100000)
    nodes lower N (1/10000) R hnodes hstart ?_ hlower hfar hstrict
  intro i hi t ht
  have hnode : (1:ℝ) ≤ nodes i := by
    rw [← hstart]
    exact hnodes (Nat.zero_le i)
  exact (E2605_uniform_100000_tail t (hnode.trans ht.1.le)).le

#print axioms E2605_grid_without_fourier_tail
end GPT6Strike
