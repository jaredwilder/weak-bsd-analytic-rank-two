import FormalConjectures.Millennium.BSD
import Mathlib

/-! A direct normalization calculation for elliptic local L-series factors. -/

namespace GPT6WeakBSD

open WeierstrassCurve

theorem local_series_coeff_one
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    (W.localPowerSeries R).constantCoeff = 1 := by
  simp [WeierstrassCurve.localPowerSeries]

theorem local_euler_factor_coeff_one
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    (W.localEulerFactor R) 1 = 1 := by
  rw [WeierstrassCurve.localEulerFactor, ArithmeticFunction.ofPowerSeries_apply_one]
  exact local_series_coeff_one R W

#print axioms GPT6WeakBSD.local_series_coeff_one
#print axioms GPT6WeakBSD.local_euler_factor_coeff_one
end GPT6WeakBSD
