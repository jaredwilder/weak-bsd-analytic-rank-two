import ShiftToUpperHalfPlane
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
/-!
The exact composite quadratic Gauss-normalization, NOT an arbitrary
nonzero complex denominator: tau(chi2605)^2=2605 via actual
FULL DFT inversion and positive χ(-1)=1.
-/
namespace GPT6HardTrace
open Complex DirichletCharacter GPT6HardGZK
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem actual_character_even_at_minus_one :
  GPT6HardGZK.χ2605 (-1:ZMod 2605) = 1 := by
  have h := chi2605_eq_jacobi_all_integers (-1)
  change χ2605 (-1:ZMod 2605) = (jacobiSym (-1:ℤ) 2605:ℂ) at h
  rw [h, jacobiSym.at_neg_one (by decide : Odd 2605)]
  norm_num

private theorem actual_character_even (z:ZMod 2605) :
   χ2605 (-z)=χ2605 z := by
  rw [←neg_one_mul,map_mul,actual_character_even_at_minus_one,one_mul]

private theorem actual_character_DFT_eigen (z:ZMod 2605) :
   ZMod.dft (χ2605:ZMod 2605→ℂ) z =
   gaussSum χ2605 ZMod.stdAddChar * χ2605 z := by
  rw [IsPrimitive.fourierTransform_eq_inv_mul_gaussSum
      actual_twist_character_primitive]
  rw [actual_twist_character_inverse_eq_self]
  rw [actual_character_even]
  ring

/-- The TRUE nonzero Gauss normalization for the composite modulus
2605 is one of the two algebraic roots ±√2605, proved from exact
DFT inversion and parity, not a prime-field substitution. -/
theorem actual_E2605_gauss_sum_square :
  (gaussSum χ2605 ZMod.stdAddChar)^2 = (2605:ℂ) := by
  let τ : ℂ := gaussSum χ2605 ZMod.stdAddChar
  have hfun : ZMod.dft (χ2605:ZMod 2605→ℂ) =
     fun z => τ * χ2605 z := by
     funext z; exact actual_character_DFT_eigen z
  have hdouble := ZMod.dft_dft (χ2605:ZMod 2605→ℂ)
  have heval := congrFun hdouble (1:ZMod 2605)
  rw [hfun,ZMod.dft_const_mul] at heval
  have hDFTone := actual_character_DFT_eigen (1:ZMod 2605)
  change τ * ZMod.dft (χ2605:ZMod 2605→ℂ) 1 =
       (2605:ℂ) * χ2605 (-1:ZMod 2605) at heval
  rw [hDFTone,chi2605_one,actual_character_even_at_minus_one] at heval
  simpa only [mul_one, pow_two, τ] using heval

#print axioms actual_character_even_at_minus_one
#print axioms actual_character_DFT_eigen
#print axioms actual_E2605_gauss_sum_square
end GPT6HardTrace
