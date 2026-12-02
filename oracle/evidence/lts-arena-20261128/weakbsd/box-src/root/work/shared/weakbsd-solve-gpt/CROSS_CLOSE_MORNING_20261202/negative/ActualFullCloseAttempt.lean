import FinalAuxClose
import CM71Kummer
import ConjEigen
/-! Unmodified exact targets. Negative test, deliberately excluded from release. -/
namespace CrossCloseMorning
open CrossCloseDescent groupCohomology
set_option maxHeartbeats 1000000
noncomputable section
theorem actual_first_moment_zero_strike : FearlessExplicitClose.H 1=0 := by
  apply E2605_first_moment_of_K71_descent (U:=ZMod 3) (P:=ℕ)
  intro hNonzero
  aesop
#print axioms actual_first_moment_zero_strike
theorem actual_unrestricted_BSD_strike : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  exact?
#print axioms actual_unrestricted_BSD_strike
end
end CrossCloseMorning
