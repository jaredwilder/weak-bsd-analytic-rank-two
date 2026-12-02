import InverseCoefficient
import Mathlib
/-!
SOLVE campaign: MAJOR formerly open premise.
Every complex arithmetic function A normalized A(1)=1 and
satisfying |A(n)|≤n² has a genuine Dirichlet-convolution inverse I
whose L-series is absolutely summable for EVERY Re(s)>5.
No multiplicativity needed, no modularity, no BSD assumption.
This closes the missing inverse-summability premise of other agents'
PrimeLog identity on the explicit half-plane Re(s)>5.
-/
namespace GPT6Campaign3
open Complex

theorem normalized_inverse_absolutely_summable_right
    (A : ArithmeticFunction ℂ) (h1 : A 1 = 1)
    (hA : ∀ n : ℕ, ‖A n‖ ≤ (n:ℝ)^2) :
    ∃ (I : ArithmeticFunction ℂ),
      A * I = 1 ∧
        ∀ s : ℂ, (5:ℝ) < s.re →
          LSeriesSummable (fun n => I n) s := by
  obtain ⟨I,hI,hCoeff⟩ :=
    normalized_dirichlet_inverse_coeff_bound A h1 hA
  refine ⟨I,hI,?_⟩
  intro s hs
  apply LSeriesSummable_of_le_const_mul_rpow hs
  refine ⟨1,fun n hn => ?_⟩
  have hc := hCoeff n
  calc
    ‖I n‖ ≤ (n:ℝ)^4 := hc
    _ = (1:ℝ) * (n:ℝ)^((5:ℝ)-1) := by
      norm_num [Real.rpow_natCast]

#print axioms normalized_inverse_absolutely_summable_right
end GPT6Campaign3
