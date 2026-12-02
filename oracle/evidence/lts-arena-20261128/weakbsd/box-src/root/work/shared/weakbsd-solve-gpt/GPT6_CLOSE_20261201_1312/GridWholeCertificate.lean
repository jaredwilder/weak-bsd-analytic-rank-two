import GridIntegral
import PositiveHalfTwoInput
import FearlessMomentGrid
/-!
Finitary, rigorously parameterized certificate for the *actual* E2605 rank-three
BSD instance. Supplies no rank-law assumption beyond the published (but not yet
formalized) rank-one GZK implication, and asks for explicit cell arithmetic,
uniform coefficient tails, and far-end tail. Fulfilling these from certified
rational arithmetic would complete E2605 weak BSD, not universal weak BSD.
-/
namespace GPT6CloseRankThree
open GPT6CloseGrid FearlessExplicit2605 FearlessSquarefreeAnalytic
open FearlessClose2605Final MeasureTheory Set Finset

noncomputable def integrand (t : ℝ) : ℝ :=
  Real.log t ^ 3 * FearlessExplicit2605.F t

noncomputable def panelLower
    (a : ℕ → ℤ) (S : Finset ℕ) (t0 t1 ε : ℝ) : ℝ :=
  (t1-t0)*lowerWeighted
    ((∑ n ∈ S, lowerTerm a FearlessExplicit2605.C t0 t1 n) - ε)
    (Real.log t0 ^ 3) (Real.log t1 ^ 3)

/-- A **finite-number-of-panels certificate**: each rational panel lower
bound and actual tail suffice to establish positive third central moment.
This theorem does NOT assert the panel bounds or the tail as proven. -/
theorem E2605_of_finite_grid_certificate
    (hGZK : PublishedGZK2605)
    (a : ℕ → ℤ) (S : Finset ℕ)
    (nodes : ℕ → ℝ) (lower : ℕ → ℝ)
    (N : ℕ) (ε R : ℝ)
    (hnodes : Monotone nodes) (hstart : nodes 0 = 1)
    (htail : ∀ i < N, ∀ t ∈ Ioc (nodes i) (nodes (i+1)),
       |FearlessExplicit2605.F t -
          (∑ n ∈ S, approx a FearlessExplicit2605.C t n)| ≤ ε)
    (hlower : ∀ i < N, lower i ≤
       panelLower a S (nodes i) (nodes (i+1)) ε)
    (hfar : -R ≤ ∫ t in Ioi (nodes N), integrand t)
    (hstrict : R < ∑ i ∈ Finset.range N, lower i) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (W 2605).toAffine := by
  have hinter : IntegrableOn integrand (Ioi (1 : ℝ)) := by
    change IntegrableOn (fun t : ℝ => Real.log t ^ 3 * FearlessExplicit2605.F t) (Ioi (1 : ℝ))
    exact (FearlessExplicitClose.moment_integrable 3).mono_set (Ioi_subset_Ioi (by norm_num))
  have hcell : ∀ i < N, lower i ≤
      ∫ t in Ioc (nodes i) (nodes (i+1)), integrand t := by
    intro i hi
    have h1 : (1 : ℝ) ≤ nodes i := by
      rw [← hstart]
      exact hnodes (Nat.zero_le i)
    have h2 : nodes i ≤ nodes (i+1) := hnodes (Nat.le_succ i)
    have hint : IntegrableOn integrand (Ioc (nodes i) (nodes (i+1))) := by
      exact hinter.mono_set (fun t ht => by
        change 1 < t
        exact lt_of_le_of_lt h1 ht.1)
    calc
      lower i ≤ panelLower a S (nodes i) (nodes (i+1)) ε := hlower i hi
      _ ≤ ∫ t in Ioc (nodes i) (nodes (i+1)), integrand t := by
        exact lower_cell_of_signed_fourier_tail a S FearlessExplicit2605.F
          FearlessExplicit2605.C (nodes i) (nodes (i+1)) ε
          FearlessExplicit2605.Cpos.le h1 h2 hint (htail i hi)
  have htotal := FearlessMomentGrid.full_lower integrand nodes lower N R
    hnodes hstart hinter hcell hfar
  have hpositive : 0 < ∫ t in Ioi (1 : ℝ), integrand t := by
    linarith
  exact E2605_BSD_of_gzk_and_positive_half_two_inputs hGZK hpositive

#print axioms E2605_of_finite_grid_certificate
end GPT6CloseRankThree
