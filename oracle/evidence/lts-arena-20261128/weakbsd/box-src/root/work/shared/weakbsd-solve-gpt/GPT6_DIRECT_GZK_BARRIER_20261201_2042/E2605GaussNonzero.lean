import E2605ActualFourier
import Mathlib
import Mathlib.Analysis.Fourier.ZMod
/-!
This proves the actual Gauss-sum denominator of χ2605 is NONZERO
using Fourier inversion on the full finite module ZMod 2605, not a
finite-field theorem that fails for composite modulus. Thus one may
rigorously divide the actual E2605↔E32 Fourier identity.
-/
namespace GPT6HardGZK
open DirichletCharacter Complex
set_option maxHeartbeats 100000000
set_option maxRecDepth 10000

/-- Composite-conductor primitive Dirichlet Gauss sum is nonzero,
via injectivity of full discrete Fourier transform plus χ(1)=1.
A truly analytic kernel proof; not finite-numeral sampling. -/
theorem actual_E2605_gauss_sum_ne_zero :
  gaussSum χ2605 ZMod.stdAddChar ≠ 0 := by
  intro hzero
  have hfourier : ZMod.dft (χ2605:ZMod 2605→ℂ) = 0 := by
    funext k
    rw [DirichletCharacter.IsPrimitive.fourierTransform_eq_inv_mul_gaussSum
       actual_twist_character_primitive k,hzero]
    simp
  have hchi : (χ2605:ZMod 2605→ℂ) = 0 := by
    apply ZMod.dft.injective
    simpa only [map_zero] using hfourier
  have hone := congrFun hchi (1:ZMod 2605)
  simp only [chi2605_one,Pi.zero_apply] at hone
  norm_num at hone

/-- Exact, non-singular Fourier recovery of the original E2605
Hasse–Weil modular form from the low-level X₀(32) CM Fourier form.
No division by a hypothetical or possibly zero Gauss factor. -/
theorem actual_E2605_recovery_from_low_level_32
   (q:ℂ) (hq:‖q‖<1) :
   FearlessUniversalFourier.disk (FearlessSquarefreeAnalytic.W 2605) q =
   (∑ b:ZMod 2605, χ2605 b *
     FearlessUniversalFourier.disk E32Q (q*ZMod.stdAddChar b)) /
     gaussSum χ2605 ZMod.stdAddChar := by
  rw [actual_E2605_fourier_equals_Gauss_twisted_E32 q hq]
  field_simp [actual_E2605_gauss_sum_ne_zero]

#print axioms actual_E2605_gauss_sum_ne_zero
#print axioms actual_E2605_recovery_from_low_level_32
end GPT6HardGZK
