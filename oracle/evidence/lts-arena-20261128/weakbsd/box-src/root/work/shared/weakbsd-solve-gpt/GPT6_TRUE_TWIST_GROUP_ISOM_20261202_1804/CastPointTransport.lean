import ScaleGroupEquiv
/-! Typed congruence transport for the *actual* Mathlib affine
elliptic group under a proven equation of Weierstrass curves. This
explicit additive equivalence has a kernel-checkable point_some lemma,
removing the brittleness of implicit rw-generated Eq.rec casts. -/
namespace GPT6TrueTwistScale
open WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
variable {K:Type*} [Field K] [DecidableEq K]
variable {A B:Affine K}

noncomputable def changeCurvePoints (h:A=B) : A.Point ≃+ B.Point :=
  h ▸ AddEquiv.refl A.Point

@[simp] theorem changeCurvePoints_zero (h:A=B) :
  changeCurvePoints h 0=0 := map_zero _

@[simp] theorem changeCurvePoints_some (h:A=B) (x y:K)
  (ha:A.Nonsingular x y) :
    changeCurvePoints h (Point.some x y ha)=
      Point.some x y (h ▸ ha) := by
  cases h
  rfl

#print axioms changeCurvePoints_zero
#print axioms changeCurvePoints_some
end
end GPT6TrueTwistScale
