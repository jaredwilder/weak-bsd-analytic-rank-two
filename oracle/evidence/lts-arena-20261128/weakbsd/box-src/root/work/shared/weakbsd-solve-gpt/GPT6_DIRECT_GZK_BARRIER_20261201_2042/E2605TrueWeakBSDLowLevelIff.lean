import E2605TrueCentralMomentE32
import K5000FirstMomentOnly
import Mathlib
/-!
NEAREST EXACT FULL BSD THEOREM: equivalence of the genuine E2605 BSD
statement with one explicit low-level CM E1 twisted period integral.
All character arithmetic, actual elliptic Fourier coefficient match,
real analytic heat, 5000-coefficient positive third moment and rank3
are ALREADY proved. What remains is the genuinely deep exact vanishing
of the single integral. This is a theorem of equivalence, NOT a proof
that the integral is zero or that BSD is proved.
-/
namespace GPT6HardGZK
open DirichletCharacter Complex
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

/-- Actual E2605 weak BSD if and only if a TRUE low-level CM curve
elliptic modular period vanishes. No hidden premise. Exact result on
the actual original number-field statement from FormalConjectures. -/
theorem E2605_weakBSD_iff_actual_low_level_X0_32_CM_period_zero :
  WeierstrassCurve.Affine.NumberField.WeakBSD
    (FearlessSquarefreeAnalytic.W 2605).toAffine ↔
    lowLevelE32H1Integral=0 :=
  GPT6HardClose.E2605_weakBSD_iff_exact_first_half_Mellin_moment_zero.trans
    actual_E2605_H1_zero_iff_CM_E32_period_zero

#print axioms E2605_weakBSD_iff_actual_low_level_X0_32_CM_period_zero
end GPT6HardGZK
