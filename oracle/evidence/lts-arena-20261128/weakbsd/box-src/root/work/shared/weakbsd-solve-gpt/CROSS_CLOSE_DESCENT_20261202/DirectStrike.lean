import E2605Descent
import DerivedCocycle
import DerivativeOperator
import ThreeTorsion
import DescentControls
set_option maxHeartbeats 1000000
theorem E2605_first_moment_direct : FearlessExplicitClose.H 1 = 0 := by
  exact?
#print axioms E2605_first_moment_direct
theorem whole_direct : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  exact?
#print axioms whole_direct
