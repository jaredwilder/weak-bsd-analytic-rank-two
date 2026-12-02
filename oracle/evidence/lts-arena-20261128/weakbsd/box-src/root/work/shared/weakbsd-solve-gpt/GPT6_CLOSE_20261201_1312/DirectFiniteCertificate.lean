
import GridIntegral
import PositiveHalfTwoInput
import GeometricTailMono
import FearlessMomentGrid
/-!
E2605 weak BSD from a FINITE grid of explicitly defined real-arithmetic
bounds, plus the published (not yet formalized here) GZK rank-one theorem.
No arbitrary Fourier-tail hypothesis: the actual L-series coefficient bound
and exact quadratic-geometric tail monotonicity are proved by Lean.
Remaining cell bounds, far-tail estimate and global margin must be certified.
-/
namespace GPT6CloseRankThree
open GPT6CloseGrid GPT6CloseActualEuler FearlessExplicit2605
open FearlessClose2605Final FearlessSquarefreeAnalytic
open FearlessSeriesBracket MeasureTheory Set Finset

noncomputable def certifiedPanelLower (K : ℕ) (u v : ℝ) : ℝ :=
  (v-u) * lowerWeighted
    ((∑ n ∈ selected K, lowerTerm a FearlessExplicit2605.C u v n) -
      FearlessSeriesBracket.tail (FearlessSeriesBracket.q FearlessExplicit2605.C u) (K+1))
    (Real.log u ^ 3) (Real.log v ^ 3)

theorem E2605_BSD_of_actual_finite_grid
    (hGZK : PublishedGZK2605)
    (nodes : ℕ → ℝ) (N K : ℕ) (R : ℝ)
    (hnodes : Monotone nodes) (hstart : nodes 0 = 1)
    (hfar : -R ≤ ∫ t in Ioi (nodes N),
      Real.log t ^ 3 * FearlessExplicit2605.F t)
    (hmargin : R <
      ∑ i ∈ Finset.range N, certifiedPanelLower K (nodes i) (nodes (i+1))) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (W 2605).toAffine := by
  let f : ℝ → ℝ := fun t => Real.log t ^ 3 * FearlessExplicit2605.F t
  have hint0 : IntegrableOn f (Ioi (0 : ℝ)) :=
    FearlessExplicitClose.moment_integrable 3
  have hint : IntegrableOn f (Ioi (1 : ℝ)) :=
    hint0.mono_set (Ioi_subset_Ioi (by norm_num))
  have hcell : ∀ i < N,
      certifiedPanelLower K (nodes i) (nodes (i+1)) ≤
      ∫ t in Ioc (nodes i) (nodes (i+1)), f t := by
    intro i hi
    have hu : (1 : ℝ) ≤ nodes i := by
      rw [← hstart]
      exact hnodes (Nat.zero_le i)
    have huv : nodes i ≤ nodes (i+1) :=
      hnodes (Nat.le_succ i)
    have hintcell : IntegrableOn f (Ioc (nodes i) (nodes (i+1))) :=
      hint.mono_set (fun _ hx => lt_of_le_of_lt hu hx.1)
    have htail : ∀ t ∈ Ioc (nodes i) (nodes (i+1)),
        |FearlessExplicit2605.F t -
          (∑ n ∈ selected K,
            approx a FearlessExplicit2605.C t n)| ≤
        FearlessSeriesBracket.tail
          (FearlessSeriesBracket.q FearlessExplicit2605.C (nodes i)) (K+1) := by
      intro t ht
      exact E2605_tail_uniform_on_right K (nodes i) t
        (lt_of_lt_of_le one_pos hu) ht.1.le
    simpa only [certifiedPanelLower] using
      lower_cell_of_signed_fourier_tail a (selected K)
        FearlessExplicit2605.F FearlessExplicit2605.C (nodes i) (nodes (i+1))
        (FearlessSeriesBracket.tail
          (FearlessSeriesBracket.q FearlessExplicit2605.C (nodes i)) (K+1))
        FearlessExplicit2605.Cpos.le hu huv hintcell htail
  have htotal := FearlessMomentGrid.full_lower f nodes
    (fun i => certifiedPanelLower K (nodes i) (nodes (i+1))) N R
    hnodes hstart hint hcell hfar
  have hpositive : 0 < ∫ t in Ioi (1 : ℝ), f t := by
    linarith
  exact E2605_BSD_of_gzk_and_positive_half_two_inputs hGZK hpositive

#print axioms E2605_BSD_of_actual_finite_grid
end GPT6CloseRankThree
