import ActualGauss2605
import E2605GaussNonzero
import Mathlib
/-!
Exact normalized genuine E2605/E32 Fourier identity with no division
by an unknown transcendental Gauss scalar: since G^2=2605, 1/G=G/2605.
One remaining scalar sign is unavoidable without the Gauss sign theorem.
-/
namespace GPT6CompositeGauss
open GPT6HardGZK
set_option maxHeartbeats 10000000

private noncomputable abbrev G : ℂ := gaussSum χ2605 ZMod.stdAddChar

theorem actual_gauss_inverse_exact :
  (gaussSum χ2605 ZMod.stdAddChar)⁻¹ =
  gaussSum χ2605 ZMod.stdAddChar / (2605 : ℂ) := by
  have hG2 := actual_E2605_gauss_sum_square
  have hG0 := actual_E2605_gauss_sum_ne_zero
  calc
    (gaussSum χ2605 ZMod.stdAddChar)⁻¹ =
        (gaussSum χ2605 ZMod.stdAddChar)⁻¹ * 1 := by ring
    _ = (gaussSum χ2605 ZMod.stdAddChar)⁻¹ *
        (gaussSum χ2605 ZMod.stdAddChar *
        (gaussSum χ2605 ZMod.stdAddChar / (2605 : ℂ))) := by
        congr 1
        calc
          (1:ℂ) = (gaussSum χ2605 ZMod.stdAddChar)^2 / (2605:ℂ) := by rw [hG2]; norm_num
          _ = gaussSum χ2605 ZMod.stdAddChar *
              (gaussSum χ2605 ZMod.stdAddChar / (2605:ℂ)) := by ring
    _ = gaussSum χ2605 ZMod.stdAddChar / (2605 : ℂ) := by
        rw [← mul_assoc, inv_mul_cancel₀ hG0, one_mul]

theorem actual_E2605_twisted_fourier_normalized
    (q : ℂ) (hq : ‖q‖ < 1) :
    FearlessUniversalFourier.disk (FearlessSquarefreeAnalytic.W 2605) q =
      (gaussSum χ2605 ZMod.stdAddChar / (2605 : ℂ)) *
        (∑ b : ZMod 2605, χ2605 b *
          FearlessUniversalFourier.disk E32Q (q * ZMod.stdAddChar b)) := by
  rw [actual_E2605_recovery_from_low_level_32 q hq]
  rw [div_eq_mul_inv, actual_gauss_inverse_exact]
  ring

#print axioms actual_gauss_inverse_exact
#print axioms actual_E2605_twisted_fourier_normalized
end GPT6CompositeGauss
