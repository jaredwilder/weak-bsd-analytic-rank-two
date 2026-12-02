import CMInertZero
import E2605FastOneDimAllCoefficients
import Mathlib
/-!
EXACT E2605 CM COEFFICIENT MULTIPLICATIVITY, verified via the genuine
elliptic L-function arithmetic and for-all-index one-dimensional CM
identity. For coprime m,n this reduces expensive direct sqrt-radius
Gaussian lattice computation to the already-audited product of two
smaller true elliptic coefficients. No external data or new axioms.
-/
namespace GPT6CMInert
open FearlessSquarefreeAnalytic
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

theorem true_E2605_coeff_mul_of_coprime
    (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) (hc : Nat.Coprime m n) :
    (W 2605).LFunction (m*n) =
      (W 2605).LFunction m * (W 2605).LFunction n := by
  exact (WeierstrassCurve.LFunction_isMultiplicative (W 2605)).map_mul_of_coprime hc

/-- Fast one-dimensional Gaussian CM evaluator respects arithmetic
multiplicativity for all coprime positive m,n, without evaluating it. -/
theorem fast1D_mul_of_coprime
    (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) (hc : Nat.Coprime m n) :
    GPT6FastE2605.fastE2605Coeff1D (m*n) =
      GPT6FastE2605.fastE2605Coeff1D m *
      GPT6FastE2605.fastE2605Coeff1D n := by
  rw [←GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate
        (m*n) (mul_ne_zero hm hn),
      true_E2605_coeff_mul_of_coprime m n hm hn hc,
      GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate m hm,
      GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate n hn]

#print axioms true_E2605_coeff_mul_of_coprime
#print axioms fast1D_mul_of_coprime
end GPT6CMInert
