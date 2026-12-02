import RankTwoSelmerHardWall
import Mathlib
/-!
PRODUCTION EXCLUDED: real original E2605 H1 and original universal BSD
hardwall direct checker probes. Actual full-close attempted; failed
`exact?` is never an acceptable Lean proof and yields sorryAx in error
recovery. No axiom inserted, no IOU masquerading as theorem.
-/
namespace MorningKummerClose
set_option maxHeartbeats 10000000

/-- Actual E2605 first Mellin heat moment unconditional close target. -/
theorem true_E2605_H1_unconditional_hardwall : FearlessExplicitClose.H 1=0 := by
  apply true_E2605_first_moment_zero_of_ONLY_rank_two_global_control
  intro hNonzero
  exact?
#print axioms true_E2605_H1_unconditional_hardwall

/-- Actual E2605 WeakBSD unconditional close target. -/
theorem true_E2605_WeakBSD_unconditional_hardwall :
  WeierstrassCurve.Affine.NumberField.WeakBSD CrossCloseMorning.E0 := by
  apply true_E2605_weakBSD_of_ONLY_rank_two_global_control
  intro hNonzero
  exact?
#print axioms true_E2605_WeakBSD_unconditional_hardwall

/-- True ORIGINAL unrestricted all curves WeakBSD conjecture, not a
sibling or special curve statement. -/
theorem true_universal_weakBSD_unconditional_hardwall :
  type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  exact?
#print axioms true_universal_weakBSD_unconditional_hardwall
end MorningKummerClose
