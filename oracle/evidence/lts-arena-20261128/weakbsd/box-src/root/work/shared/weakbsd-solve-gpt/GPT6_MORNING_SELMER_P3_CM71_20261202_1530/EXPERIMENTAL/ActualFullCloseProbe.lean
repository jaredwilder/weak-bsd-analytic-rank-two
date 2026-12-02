import CM71TrueSevenPointNorm
import ActualE2605ThreeDescent
import RawCMPeriod
import E2605TrueWeakBSDLowLevelIff
import Mathlib
/-! DIRECT UNCONDITIONAL E2605 H1, low-level raw period, and original
all-curves WeakBSD hard-close targets. No assumptions. This is an
experiment: an elaborator-recovered theorem with sorryAx is NOT a proof.
-/
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
namespace ActualMorningHardWall

theorem actual_E2605_exact_first_moment_zero : FearlessExplicitClose.H 1=0 := by
  exact?
#print axioms actual_E2605_exact_first_moment_zero

theorem actual_E2605_CM_raw_period_zero : GPT6CompositeGauss.rawE32TwistedH1=0 := by
  exact?
#print axioms actual_E2605_CM_raw_period_zero

theorem actual_all_rational_elliptic_curves_weakBSD :
  type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  exact?
#print axioms actual_all_rational_elliptic_curves_weakBSD
end ActualMorningHardWall
