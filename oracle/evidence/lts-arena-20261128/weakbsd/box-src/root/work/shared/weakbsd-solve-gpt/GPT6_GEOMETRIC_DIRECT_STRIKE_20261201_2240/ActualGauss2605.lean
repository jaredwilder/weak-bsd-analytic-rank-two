import GaussSquareComposite
import Actual2605Quadratic
import Mathlib
/-!
Apply the new all-composite Fourier double-inversion theorem to the
ACTUAL primitive even quadratic character χ2605 defining E2605.
This gives the exact normalization G(χ2605)^2=2605, with no numerical
oracle and no finite-field substitution at a composite conductor.
-/
namespace GPT6CompositeGauss
open GPT6HardGZK DirichletCharacter
set_option maxHeartbeats 10000000

theorem actual_character_even :
    χ2605 (-1 : ZMod 2605) = 1 := by
  have h := chi2605_eq_jacobi_all_integers (-1)
  have hj : jacobiSym (-1) 2605 = 1 := by
    rw [jacobiSym.at_neg_one (by decide : Odd 2605)]
    norm_num [ZMod.χ₄]
  simpa only [Int.cast_neg, Int.cast_one, hj, Int.cast_one] using h

theorem actual_E2605_gauss_sum_square :
    gaussSum χ2605 ZMod.stdAddChar ^ 2 = (2605 : ℂ) := by
  exact primitive_even_quadratic_gauss_square χ2605
    actual_twist_character_primitive actual_twist_character_square_one
    actual_character_even

#print axioms actual_character_even
#print axioms actual_E2605_gauss_sum_square
end GPT6CompositeGauss
