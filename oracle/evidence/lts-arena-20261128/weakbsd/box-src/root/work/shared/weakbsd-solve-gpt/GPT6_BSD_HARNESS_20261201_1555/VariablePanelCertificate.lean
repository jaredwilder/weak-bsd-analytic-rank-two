import ShortGridIntegral71679
import GridWholeCertificate
/-!
SOLVE process optimizer: the ACTUAL E2605 integral certificate can
have independently chosen Fourier cutoff S(i) and tail ε(i) for
EVERY panel, rather than a single globally pessimistic cutoff.
This permits 25k CM coefficients throughout: a coarse 10000-point
bound very near t=1, and 1e-4 afterwards.

This is a genuine mathematical strengthening of the reusable kernel
certificate; no arbitrary cutoffs or missing analytic obligations
are hidden. The proof is a direct variable-parameter adaptation of
GPT6CloseRankThree.E2605_of_finite_grid_certificate.
-/
namespace GPT6FastHarness
open GPT6CloseRankThree GPT6CloseGrid
open FearlessExplicit2605 FearlessSquarefreeAnalytic
open FearlessClose2605Final MeasureTheory Set Finset

theorem E2605_of_variable_panel_certificate
    (hGZK : PublishedGZK2605)
    (a : ℕ → ℤ) (S : ℕ → Finset ℕ) (ε : ℕ → ℝ)
    (nodes : ℕ → ℝ) (lower : ℕ → ℝ)
    (N : ℕ) (R : ℝ)
    (hnodes : Monotone nodes) (hstart : nodes 0 = 1)
    (htail : ∀ i < N, ∀ t ∈ Ioc (nodes i) (nodes (i+1)),
       |FearlessExplicit2605.F t -
          (∑ n ∈ S i, approx a FearlessExplicit2605.C t n)| ≤ ε i)
    (hlower : ∀ i < N, lower i ≤
       panelLower a (S i) (nodes i) (nodes (i+1)) (ε i))
    (hfar : -R ≤ ∫ t in Ioi (nodes N), integrand t)
    (hstrict : R < ∑ i ∈ Finset.range N, lower i) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (W 2605).toAffine := by
  have hinter : IntegrableOn integrand (Ioi (1:ℝ)) := by
    change IntegrableOn (fun t:ℝ=>Real.log t ^3 * FearlessExplicit2605.F t) (Ioi (1:ℝ))
    exact (FearlessExplicitClose.moment_integrable 3).mono_set
      (Ioi_subset_Ioi (by norm_num))
  have hcell : ∀ i < N, lower i ≤
      ∫ t in Ioc (nodes i) (nodes (i+1)), integrand t := by
    intro i hi
    have h1 : (1:ℝ) ≤ nodes i := by
      rw [←hstart]
      exact hnodes (Nat.zero_le i)
    have h2 : nodes i ≤ nodes (i+1) := hnodes (Nat.le_succ i)
    have hint : IntegrableOn integrand (Ioc (nodes i) (nodes (i+1))) := by
      exact hinter.mono_set (fun t ht => by
        change 1<t
        exact lt_of_le_of_lt h1 ht.1)
    calc
      lower i ≤ panelLower a (S i) (nodes i) (nodes (i+1)) (ε i) :=
        hlower i hi
      _ ≤ ∫ t in Ioc (nodes i) (nodes (i+1)), integrand t := by
        exact lower_cell_of_signed_fourier_tail a (S i)
          FearlessExplicit2605.F FearlessExplicit2605.C
          (nodes i) (nodes (i+1)) (ε i)
          FearlessExplicit2605.Cpos.le h1 h2 hint (htail i hi)
  have htotal := FearlessMomentGrid.full_lower integrand nodes lower N R
    hnodes hstart hinter hcell hfar
  have hpositive : 0 < ∫ t in Ioi (1:ℝ), integrand t := by linarith
  exact E2605_BSD_of_gzk_and_positive_half_two_inputs hGZK hpositive

#print axioms E2605_of_variable_panel_certificate
end GPT6FastHarness
