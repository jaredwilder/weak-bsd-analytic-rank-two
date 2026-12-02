import E2605Prefix17
/-!
The actual FIRST SEVENTEEN coefficients of the rank-three curve E2605
are entirely determined and kernel checked. The whole 17-term true
finite heat-series prefix (not merely a selected arbitrary subsum)
has strictly negative sign at the actual canonical self-dual scale.
The remaining infinite Fourier tail is not bounded by this statement,
which proves neither M3 positivity nor BSD.
-/
namespace GPT6FixedPoint
open FearlessSquarefreeAnalytic

theorem E2605_prefix17_as_four_terms (q : ℝ) :
    (∑ n ∈ Finset.Icc (1:ℕ) 17,
      ((W 2605).LFunction n:ℝ)*q^n) =
      ((W 2605).LFunction 1:ℝ)*q^1 +
      ((W 2605).LFunction 9:ℝ)*q^9 +
      ((W 2605).LFunction 13:ℝ)*q^13 +
      ((W 2605).LFunction 17:ℝ)*q^17 := by
  have heq : (∑ n ∈ Finset.Icc (1:ℕ) 17,
      ((W 2605).LFunction n:ℝ)*q^n) =
      ∑ n ∈ Finset.Icc (1:ℕ) 17, (expected17 n:ℝ)*q^n := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [E2605_first_17_coefficients n (Finset.mem_Icc.mp hn)]
  rw [heq]
  simp [E2605_coefficient_1,E2605_coefficient_9,
    E2605_coefficient_13,E2605_coefficient_17,
    Finset.sum_Icc_succ_top, expected17]

theorem E2605_actual_first17_fourier_strictly_negative :
    let q : ℝ := Real.exp (-FearlessExplicit2605.C)
    (∑ n ∈ Finset.Icc (1:ℕ) 17,
      ((W 2605).LFunction n:ℝ)*q^n) < 0 := by
  simpa only [E2605_prefix17_as_four_terms] using
    E2605_actual_signed_fourterm_strictly_negative

#print axioms E2605_prefix17_as_four_terms
#print axioms E2605_actual_first17_fourier_strictly_negative
end GPT6FixedPoint
