import ScaleSlope
/-! True group law compatibility under quartic short Weierstrass
scaling, including the vertical-line addition case and all tangent
cases; proof uses the native Mathlib Point.add. -/
namespace GPT6TrueTwistScale
open WeierstrassCurve WeierstrassCurve.Affine CrossCloseOdd
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
noncomputable section
variable {K:Type*} [Field K] [CharZero K] [DecidableEq K]

theorem scale_addX (b u x₁ x₂ ℓ:K) :
  (W (b*u^4)).addX (u^2*x₁) (u^2*x₂) (u*ℓ)=u^2*(W b).addX x₁ x₂ ℓ := by
  simp [W,curve,Affine.addX]
  ring

theorem scale_addY (b u x₁ x₂ y₁ ℓ:K) :
  (W (b*u^4)).addY (u^2*x₁) (u^2*x₂) (u^3*y₁) (u*ℓ) =
   u^3 * (W b).addY x₁ x₂ y₁ ℓ := by
  simp [W,curve,Affine.addY,Affine.addX]
  ring

theorem scalePt_injective (b u:K) (hb:b≠0) (hu:u≠0) :
  Function.Injective (scalePt b u hb hu) := by
  intro P Q h
  cases P with
  | zero =>
    cases Q with
    | zero => rfl
    | some x y hQ =>
      change (Point.zero:(W (b*u^4)).Point)=Point.some _ _ _ at h
      cases h
  | some x y hP =>
    cases Q with
    | zero =>
      change Point.some _ _ _=(Point.zero:(W (b*u^4)).Point) at h
      cases h
    | some x₂ y₂ hQ =>
      have hp : u^2*x=u^2*x₂ ∧ u^3*y=u^3*y₂ := by
        simpa only [scalePt, Point.some.injEq] using h
      have hx := (scaled_x_eq_iff u hu x x₂).mp hp.1
      have hy := mul_left_cancel₀ (pow_ne_zero 3 hu) hp.2
      exact (Point.some.injEq ..).mpr ⟨hx,hy⟩

theorem scalePt_add (b u:K) (hb:b≠0) (hu:u≠0)
 (P Q:(W b).Point) :
    scalePt b u hb hu (P+Q)=scalePt b u hb hu P+scalePt b u hb hu Q := by
  cases P with
  | zero =>
    change scalePt b u hb hu Q = (0 : (W (b*u^4)).Point) + scalePt b u hb hu Q
    rw [zero_add]
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
      change scalePt b u hb hu (Point.some x₁ y₁ h₁) =
        scalePt b u hb hu (Point.some x₁ y₁ h₁) + (0 : (W (b*u^4)).Point)
      rw [add_zero]
    | some x₂ y₂ h₂ =>
      by_cases hxy:x₁=x₂ ∧ y₁= -y₂
      · have hy : y₁=(W b).negY x₂ y₂ := by simpa [W,curve,Affine.negY] using hxy.2
        have hsx : u^2*x₁=u^2*x₂ := by rw [hxy.1]
        have hsy : u^3*y₁=(W (b*u^4)).negY (u^2*x₂) (u^3*y₂) := by
          change u^3*y₁ = -(u^3*y₂) - 0*(u^2*x₂)-0
          simp [hxy.2]
        rw [Point.add_of_Y_eq hxy.1 hy]
        change scalePt b u hb hu 0 =
            Point.some (u^2*x₁) (u^3*y₁) _ + Point.some (u^2*x₂) (u^3*y₂) _
        rw [scalePt_zero,Point.add_of_Y_eq hsx hsy]
      · have hxy' : ¬(x₁=x₂ ∧ y₁=(W b).negY x₂ y₂) := by
          simpa [W,curve,Affine.negY] using hxy
        have hxyS : ¬(u^2*x₁=u^2*x₂ ∧
          u^3*y₁=(W (b*u^4)).negY (u^2*x₂) (u^3*y₂)) := by
          rintro ⟨hx,hy⟩
          apply hxy
          constructor
          · exact (scaled_x_eq_iff u hu x₁ x₂).mp hx
          · apply (scaled_neg_iff u hu y₁ y₂).mp
            simpa [W,curve,Affine.negY] using hy
        rw [Point.add_some (W:=W b) hxy']
        change Point.some (u^2*((W b).addX x₁ x₂ ((W b).slope x₁ x₂ y₁ y₂)))
           (u^3*((W b).addY x₁ x₂ y₁ ((W b).slope x₁ x₂ y₁ y₂))) _ =
          Point.some (u^2*x₁) (u^3*y₁) _ + Point.some (u^2*x₂) (u^3*y₂) _
        rw [Point.add_some (W:=W (b*u^4)) hxyS,Point.some.injEq]
        rw [true_scaled_slope b u hu x₁ x₂ y₁ y₂ (by simpa [W,curve,Affine.negY] using hxy)]
        exact ⟨(scale_addX b u x₁ x₂ _).symm,(scale_addY b u x₁ x₂ y₁ _).symm⟩

def scaleHom (b u:K) (hb:b≠0) (hu:u≠0) :
    (W b).Point →+ (W (b*u^4)).Point where
  toFun := scalePt b u hb hu
  map_zero' := rfl
  map_add' := scalePt_add b u hb hu

#print axioms scale_addX
#print axioms scale_addY
#print axioms scalePt_injective
#print axioms scalePt_add
#print axioms scaleHom
end
end GPT6TrueTwistScale
