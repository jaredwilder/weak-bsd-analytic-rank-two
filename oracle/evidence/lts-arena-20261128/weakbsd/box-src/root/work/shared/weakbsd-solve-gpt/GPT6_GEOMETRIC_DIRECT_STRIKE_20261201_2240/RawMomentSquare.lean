import RawCMPeriod
import Mathlib
/-!
The exact square of the genuine first Mellin heat moment is a
sign-free quadratic expression of the raw low-level CM period:
H1(E2605)^2 = P(E32,χ2605)^2 / 2605.
This bypasses even the ± sign of quadratic Gauss evaluation. The
identity does not assert H1=0 or P=0.
-/
namespace GPT6CompositeGauss
open GPT6HardGZK DirichletCharacter Complex
set_option maxHeartbeats 10000000

theorem actual_E2605_first_moment_square_eq_raw_period_square_div_2605 :
  (((FearlessExplicitClose.H 1):ℂ)) ^ 2 =
  rawE32TwistedH1 ^ 2 / (2605:ℂ) := by
  rw [actual_E2605_first_moment_as_raw_E32_period]
  rw [mul_pow, div_pow, actual_E2605_gauss_sum_square]
  field_simp

#print axioms actual_E2605_first_moment_square_eq_raw_period_square_div_2605
end GPT6CompositeGauss
