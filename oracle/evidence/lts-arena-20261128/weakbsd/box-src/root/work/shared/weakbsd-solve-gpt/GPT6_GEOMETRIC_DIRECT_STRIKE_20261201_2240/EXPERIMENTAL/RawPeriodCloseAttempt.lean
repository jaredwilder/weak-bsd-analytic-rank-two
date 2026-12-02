import RawCMPeriod
import Mathlib
/-!
Negative control, NOT a proof; unweakened hard scalar shot.
Compiler must reject the missing exact arithmetic/analytic cancellation.
-/
namespace GPT6HardScalarShot
theorem E2605_hard_period_close : GPT6CompositeGauss.rawE32TwistedH1 = 0 := by
  exact?
#print axioms E2605_hard_period_close
end GPT6HardScalarShot
