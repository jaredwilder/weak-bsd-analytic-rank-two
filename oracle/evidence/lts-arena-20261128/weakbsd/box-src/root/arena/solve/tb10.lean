import FormalConjectures.Millennium.BSD

/-! /solve step 10 (/thinkbigger) shot: global half of the a_p bridge, first piece.
Every local Euler factor is 1 at n = 1 (what makes the Euler product over all primes behave). -/

open PowerSeries

namespace WeierstrassCurve

theorem localEulerFactor_apply_one (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) : W.localEulerFactor R 1 = 1 := by
  unfold localEulerFactor localPowerSeries
  rw [ArithmeticFunction.ofPowerSeries_apply_one]
  simp

end WeierstrassCurve
