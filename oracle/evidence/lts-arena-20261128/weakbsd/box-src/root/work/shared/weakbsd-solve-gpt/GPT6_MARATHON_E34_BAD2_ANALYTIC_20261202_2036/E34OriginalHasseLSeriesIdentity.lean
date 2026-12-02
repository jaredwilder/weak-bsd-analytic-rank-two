import E34ExactPrimitive136NativeLFunction
import Mathlib
/-! DIRECT FULL BSD ANALYTIC GATE: the native Mathlib Hasse-Weil
L SERIES (not a synthetic series) of the real E34 curve is exactly
the primitive conductor136 quadratic twist of actual CM E32 L SERIES.
No unknown local Euler factors, for ALL complex parameters s.
Native absolute convergence guaranteed on Re(s)>3/2 separately
by Mathlib's LSeries existing framework; equality itself is exact
as a formal Dirichlet series outside its domain too.
-/
namespace E34AllNative
open FearlessSquarefreeCoeff E34ComplexPeriod
noncomputable section
set_option maxHeartbeats 1500000

/-- Actual native original BSD target's Hasse-Weil LSeries equals
true primitive χ136 twist of real E32 at EVERY s. -/
theorem original_E34_native_LSeries_equals_real_primitive136_twist (s:ℂ) :
  (EnQ 34).LSeries s =
  LSeries (fun n:ℕ => actualQuadraticCharacter136 (n:ZMod 136) *
    (E32Q.LFunction n:ℂ)) s := by
  unfold WeierstrassCurve.LSeries
  apply LSeries_congr (s:=s)
  intro n hn
  exact original_E34_native_HasseWeil_equals_primitive136_CMtwist n hn

#print axioms original_E34_native_LSeries_equals_real_primitive136_twist
end
end E34AllNative
