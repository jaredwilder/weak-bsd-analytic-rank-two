import RawCMPeriod
import E2605TrueWeakBSDLowLevelIff
import Actual80755LinearRankZero
import Mathlib
set_option maxHeartbeats 5000000
/-! Direct original full-close attempts; NOT production and no stubs
accepted. The elaborator's exact? fallback to the original admitted
statement must be marked sorryAx and rejected. -/
namespace BSDOriginalHardwall
open GPT6HardGZK

theorem E2605_actual_first_moment_zero :
  GPT6HardGZK.lowLevelE32H1Integral=0 := by
  exact?

#print axioms E2605_actual_first_moment_zero

theorem universal_weakBSD_full :
  type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  exact?

#print axioms universal_weakBSD_full
end BSDOriginalHardwall
