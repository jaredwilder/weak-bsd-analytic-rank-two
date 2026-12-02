import Mathlib

/-! /solve run 2 step 9 (/jspace) shot. Anomaly: `integralModel` is a `choose`, but the lift of an integral
curve is UNIQUE because R → K is injective (fraction field). So the choice can never matter, and Mathlib's
`map_variableChange` carries an integral change of variables straight through reduction. -/

namespace WeierstrassCurve

variable (R : Type*) [CommRing R] [IsDomain R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- Any integral lift equals the chosen `integralModel`. -/
theorem integralModel_eq_of_baseChange (W : WeierstrassCurve K) [IsIntegral R W]
    (W' : WeierstrassCurve R) (h : W'⁄K = W) : integralModel R W = W' := by
  have hinj := IsFractionRing.injective R K
  have e := (baseChange_integralModel_eq R W).trans h.symm
  ext <;> apply hinj
  · exact congrArg WeierstrassCurve.a₁ e
  · exact congrArg WeierstrassCurve.a₂ e
  · exact congrArg WeierstrassCurve.a₃ e
  · exact congrArg WeierstrassCurve.a₄ e
  · exact congrArg WeierstrassCurve.a₆ e

/-- An integral change of variables commutes with taking integral models. -/
theorem integralModel_variableChange (W' : WeierstrassCurve R) (C' : VariableChange R)
    [IsIntegral R ((C'.map (algebraMap R K)) • (W'⁄K))] :
    integralModel R ((C'.map (algebraMap R K)) • (W'⁄K)) = C' • W' := by
  apply integralModel_eq_of_baseChange
  exact (map_variableChange W' C' (algebraMap R K)).symm

end WeierstrassCurve
