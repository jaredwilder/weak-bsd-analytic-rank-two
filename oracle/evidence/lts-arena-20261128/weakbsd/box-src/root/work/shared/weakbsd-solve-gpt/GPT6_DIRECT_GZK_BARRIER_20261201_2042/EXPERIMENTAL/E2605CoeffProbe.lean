import Actual2605Quadratic
import FearlessExplicit2605
import FearlessUniversalFourier
import Mathlib
#check E32Q
#check FearlessSquarefreeAnalytic.W
#check FearlessSquarefreeCoeff.En_family_coeff_sqfree
#check FearlessGlobal.elliptic_coefficient_bound
#check FearlessUniversalFourier.summable_disk
#check FearlessUniversalFourier.disk
#check FearlessUniversalFourier.a
#check FearlessGlobal.LFunction_zero
#check WeierstrassCurve.LFunction
example : (E32Q.LFunction 0:ℂ)=0 := by simp
example : ((FearlessSquarefreeAnalytic.W 2605).LFunction 0:ℂ)=0 := by simp
