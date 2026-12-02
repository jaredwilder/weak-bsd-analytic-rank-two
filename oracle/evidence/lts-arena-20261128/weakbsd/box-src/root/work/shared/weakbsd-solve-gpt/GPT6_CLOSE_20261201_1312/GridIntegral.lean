import GridBounds
/-! Lift a rational lower integrand envelope to an exact definite integral.
Finite signed-exponential grid bounds from GridBounds supply the envelope.
-/
namespace GPT6CloseGrid
open MeasureTheory Set

theorem lower_integral_cell
    (f : ℝ → ℝ) (a b L : ℝ) (hab : a ≤ b)
    (hf : IntegrableOn f (Ioc a b))
    (hl : ∀ t ∈ Ioc a b, L ≤ f t) :
    (b-a)*L ≤ ∫ t in Ioc a b, f t := by
  have hconst : (∫ t in Ioc a b, L) = (b-a)*L := by
    simp [MeasureTheory.integral_const, Real.volume_Ioc,
      measureReal_def, ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul]
  rw [← hconst]
  have hfinite : volume (Ioc a b) ≠ ⊤ := by simp [Real.volume_Ioc]
  exact setIntegral_mono_on (integrableOn_const hfinite) hf measurableSet_Ioc hl

#print axioms lower_integral_cell
end GPT6CloseGrid

namespace GPT6CloseGrid
open MeasureTheory Set

/-- Exact mathematical content of one row of the E2605 rational interval
certificate. A supplied uniform Fourier-tail bound on a cell and real
integrability give a certified cell integral lower bound. No numerical or
Euler-series claim is assumed implicitly; all assumptions are visible. -/
theorem lower_cell_of_signed_fourier_tail
    (a : ℕ → ℤ) (S : Finset ℕ) (f : ℝ → ℝ)
    (c t0 t1 ε : ℝ)
    (hc : 0 ≤ c) (ht0 : 1 ≤ t0) (ht : t0 ≤ t1)
    (hint : IntegrableOn (fun t : ℝ => Real.log t ^ 3 * f t) (Ioc t0 t1))
    (htail : ∀ t ∈ Ioc t0 t1,
      |f t - (∑ n ∈ S, approx a c t n)| ≤ ε) :
    (t1-t0) *
      lowerWeighted
        ((∑ n ∈ S, lowerTerm a c t0 t1 n) - ε)
        (Real.log t0 ^ 3) (Real.log t1 ^ 3) ≤
      ∫ t in Ioc t0 t1, Real.log t ^ 3 * f t := by
  apply lower_integral_cell (fun t : ℝ => Real.log t ^ 3 * f t)
    t0 t1 _ ht hint
  intro t hmem
  have h0 : t0 ≤ t := le_of_lt hmem.1
  have h1 : t ≤ t1 := hmem.2
  obtain ⟨hSlo, hShi⟩ := finite_signed_heat_enclosure a S c t0 t t1 hc h0 h1
  have ht0' : 0 ≤ Real.log t0 ^ 3 := (log_cube_mono_on_interval t0 t t1 ht0 h0 h1).1
  obtain ⟨hW0,hW1,hW2⟩ := log_cube_mono_on_interval t0 t t1 ht0 h0 h1
  have hl : (∑ n ∈ S, lowerTerm a c t0 t1 n) - ε ≤ f t := by
    have hl0 := (abs_le.mp (htail t hmem)).1
    linarith
  have hr : f t ≤ (∑ n ∈ S, upperTerm a c t0 t1 n) + ε := by
    have hr0 := (abs_le.mp (htail t hmem)).2
    linarith
  have h := (signed_weighted_interval _ _ _ _ _ _ hl hr hW0 hW1 hW2).1
  simpa only [mul_comm] using h

#print axioms lower_cell_of_signed_fourier_tail
end GPT6CloseGrid
