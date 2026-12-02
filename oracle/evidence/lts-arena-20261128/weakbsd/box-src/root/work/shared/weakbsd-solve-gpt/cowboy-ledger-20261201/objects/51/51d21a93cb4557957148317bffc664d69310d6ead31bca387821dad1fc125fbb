import FormalConjectures.Millennium.BSD
/-! /solve#5 step 13 kbk r1: rank is an isomorphism invariant - any group iso of Mordell-Weil groups
gives equal finrank; plus a probe for Mathlib's variable-change map on points. -/

theorem finrank_point_eq_of_addEquiv (E E' : WeierstrassCurve.Affine ℚ) (e : E.Point ≃+ E'.Point) :
    Module.finrank ℤ E.Point = Module.finrank ℤ E'.Point :=
  LinearEquiv.finrank_eq e.toIntLinearEquiv

#print axioms finrank_point_eq_of_addEquiv
open WeierstrassCurve in
#check @WeierstrassCurve.Affine.Point.map
#check @WeierstrassCurve.VariableChange
