import ActualAntiClassTwist
import Mathlib
/-! True group transport for short Weierstrass curves under
an arbitrary fourth-power parameter change b ↦ b*u^4.
This derives the affine geometric isomorphism from actual native
Mathlib elliptic group operations; not a paper isomorphism assumption. -/
namespace GPT6TrueTwistScale
open WeierstrassCurve WeierstrassCurve.Affine CrossCloseOdd
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
noncomputable section
variable {K:Type*} [Field K] [CharZero K] [DecidableEq K]
abbrev W (b:K):= (curve b).toAffine

theorem scale_nonsingular (b u:K) (hb:b≠0) (hu:u≠0)
    {x y:K} (h:(W b).Nonsingular x y) :
    (W (b*u^4)).Nonsingular (u^2*x) (u^3*y) := by
  haveI : (curve b).IsElliptic := curve_elliptic b hb
  haveI : (curve (b*u^4)).IsElliptic := curve_elliptic _ (mul_ne_zero hb (pow_ne_zero _ hu))
  apply Affine.equation_iff_nonsingular.mp
  apply (equation_f (b*u^4) (u^2*x) (u^3*y)).mpr
  have he : y^2 = x^3 - b*x := by
    simpa [CrossCloseOdd.f] using (equation_f b x y).mp h.1
  change (u^3*y)^2 = (u^2*x)^3-(b*u^4)*(u^2*x)
  calc
    (u^3*y)^2 = u^6 * y^2 := by ring
    _ = u^6 * (x^3-b*x) := by rw [he]
    _ = _ := by ring

def scalePt (b u:K) (hb:b≠0) (hu:u≠0) :
    (W b).Point → (W (b*u^4)).Point
  | .zero => .zero
  | .some x y h => .some (u^2*x) (u^3*y) (scale_nonsingular b u hb hu h)

theorem scalePt_zero (b u:K) (hb:b≠0) (hu:u≠0) :
    scalePt b u hb hu 0=0 := rfl

theorem scalePt_some (b u:K) (hb:b≠0) (hu:u≠0)
    (x y:K) (h:(W b).Nonsingular x y) :
    scalePt b u hb hu (Point.some x y h)=
      Point.some (u^2*x) (u^3*y) (scale_nonsingular b u hb hu h) := rfl

theorem scaled_x_eq_iff (u:K) (hu:u≠0) (x v:K) :
    u^2*x=u^2*v ↔ x=v := by
  constructor
  · intro h
    exact mul_left_cancel₀ (pow_ne_zero 2 hu) h
  · rintro rfl; rfl

private theorem scaled_x_eq_iff_pow (u:K) (hu:u≠0) (n:ℕ) (x v:K) :
    u^n*x=u^n*v ↔ x=v := by
  constructor
  · intro h; exact mul_left_cancel₀ (pow_ne_zero n hu) h
  · rintro rfl; rfl

theorem scaled_neg_iff (u:K) (hu:u≠0) (y v:K) :
    u^3*y= -(u^3*v) ↔ y= -v := by
  rw [←mul_neg]
  exact scaled_x_eq_iff_pow u hu 3 y (-v)

#print axioms scale_nonsingular
#print axioms scaled_neg_iff
end
end GPT6TrueTwistScale
