import E2605GaussNonzero
import FearlessExplicit2605
import FearlessUniversalFricke
import Mathlib
/-!
This is the ACTUAL E2605 central Mellin heat (used in the H1 BSD
bridge) as a finite Gauss twist of the genuine weight-2 CM E1 Fourier
form on X0(32). Not a proxy Fourier function or a truncated q-series.
-/
namespace GPT6HardGZK
open DirichletCharacter Complex
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

/-- The actual completed-L-function heat for E2605 is recovered from
its low-level CM parent E1 through χ2605, for every real t>0.
All normalizations are the ACTUAL exponential scale C in the BSD
Mellin moment, not a rescaled arbitrary q variable. -/
theorem actual_E2605_BSD_heat_as_E32_Gauss_twist
   (t:ℝ) (ht:0<t) :
  ((FearlessExplicit2605.F t):ℂ) =
   (∑ b:ZMod 2605, χ2605 b *
     FearlessUniversalFourier.disk E32Q
       ((Real.exp (-(FearlessExplicit2605.C*t)):ℂ)*ZMod.stdAddChar b)) /
     gaussSum χ2605 ZMod.stdAddChar := by
  have hC := FearlessExplicit2605.Cpos
  have hq : ‖(Real.exp (-(FearlessExplicit2605.C*t)):ℂ)‖<1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),←Real.exp_zero]
    exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr (mul_pos hC ht))
  calc
   ((FearlessExplicit2605.F t):ℂ) =
       FearlessUniversalMellin.heat (FearlessSquarefreeAnalytic.W 2605)
         FearlessExplicit2605.C t := (FearlessExplicit2605.heat_eq t).symm
   _ = FearlessUniversalFourier.disk (FearlessSquarefreeAnalytic.W 2605)
          (Real.exp (-(FearlessExplicit2605.C*t)):ℂ) :=
        FearlessUniversalFricke.heat_disk _ _ _ hC ht
   _ = _ := actual_E2605_recovery_from_low_level_32 _ hq

#print axioms actual_E2605_BSD_heat_as_E32_Gauss_twist
end GPT6HardGZK
