import AdaptiveBatch
/-! Real positive control: use the actual E2605 Fricke law rather
than a synthetic function or an assumed BSD statement. -/
namespace FearlessWallRoutes
open FearlessUniversalCloseV3 FearlessUniversalFricke
open FearlessUniversalFrickeControls FearlessExplicit2605
open Complex
theorem E2605_moment_zero :
    moment (FearlessSquarefreeAnalytic.W 2605) C 0 = 0 := by
  apply moment_wrong_parity _ _ Cpos (-1) E2605_fricke 0
  norm_num
theorem E2605_second_moment_zero :
    moment (FearlessSquarefreeAnalytic.W 2605) C 2 = 0 := by
  apply moment_wrong_parity _ _ Cpos (-1) E2605_fricke 2
  norm_num
#print axioms E2605_moment_zero
#print axioms E2605_second_moment_zero
end FearlessWallRoutes
