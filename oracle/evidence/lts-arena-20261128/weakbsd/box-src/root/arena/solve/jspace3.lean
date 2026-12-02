import FormalConjectures.Millennium.BSD

/-! /solve step 3 (/jspace) tests: (T1) read the exact L-series the statement pins, looking for a
misformalization; (T2) define the 11a1 newform candidate eta(z)^2 eta(11z)^2 from Mathlib's eta. -/

open Complex

#check @WeierstrassCurve.LSeries
#print WeierstrassCurve.LSeries

/-- The weight-2 level-11 eta product (q-expansion of the 11a1 newform). -/
noncomputable def f11 (z : ℂ) : ℂ := ModularForm.eta z ^ 2 * ModularForm.eta (11 * z) ^ 2

#check f11
#check @WeierstrassCurve.LFunction
#print WeierstrassCurve.LFunction
