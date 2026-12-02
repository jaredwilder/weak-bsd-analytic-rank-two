import ActualShortCurveScale
/-! True secant and tangent slope compatibility of native
short Weierstrass curves under u²/u³ scaling. -/
namespace GPT6TrueTwistScale
open WeierstrassCurve WeierstrassCurve.Affine CrossCloseOdd
set_option maxHeartbeats 15000000
noncomputable section
variable {K:Type*} [Field K] [CharZero K] [DecidableEq K]

theorem true_scaled_slope (b u:K) (hu:u≠0)
    (x₁ x₂ y₁ y₂:K)
    (hxy:¬(x₁=x₂ ∧ y₁= -y₂)) :
    (W (b*u^4)).slope (u^2*x₁) (u^2*x₂) (u^3*y₁) (u^3*y₂) =
      u * (W b).slope x₁ x₂ y₁ y₂ := by
  by_cases hx:x₁=x₂
  · have hy:y₁≠ -y₂ := by intro h; exact hxy ⟨hx,h⟩
    have hxS:u^2*x₁=u^2*x₂ := by rw [hx]
    have hyS:u^3*y₁ ≠ (W (b*u^4)).negY (u^2*x₂) (u^3*y₂) := by
      have hs : (W (b*u^4)).negY (u^2*x₂) (u^3*y₂)=-(u^3*y₂) := by
        simp [W,curve,Affine.negY]
      rw [hs]
      exact fun he => hy ((scaled_neg_iff u hu y₁ y₂).mp he)
    have hyT:y₁≠(W b).negY x₂ y₂ := by
      simpa [W,curve,Affine.negY] using hy
    rw [Affine.slope_of_Y_ne hxS hyS,Affine.slope_of_Y_ne hx hyT]
    simp only [W,curve,Affine.negY] at *
    simp only [zero_mul,mul_zero,sub_zero,add_zero,zero_add] at *
    have hp : u^3≠0 := pow_ne_zero 3 hu
    have hcalc :
      (3*(u^2*x₁)^2-b*u^4)/(u^3*y₁-(-(u^3*y₁))) =
        u*((3*x₁^2-b)/(y₁-(-y₁))) := by
      calc
      (3*(u^2*x₁)^2-b*u^4)/(u^3*y₁-(-(u^3*y₁))) =
          (u^3 * (u*(3*x₁^2-b)))/(u^3*(y₁-(-y₁))) := by congr 1 <;> ring
      _ = (u*(3*x₁^2-b))/(y₁-(-y₁)) := mul_div_mul_left _ _ hp
      _ = _ := by ring
    simpa only [sub_eq_add_neg] using hcalc

  · have hxS:u^2*x₁≠u^2*x₂ := by
      intro h; exact hx ((scaled_x_eq_iff u hu x₁ x₂).mp h)
    rw [Affine.slope_of_X_ne hxS, Affine.slope_of_X_ne hx]
    calc
      (u^3*y₁-u^3*y₂)/(u^2*x₁-u^2*x₂) =
          (u^2*(u*(y₁-y₂)))/(u^2*(x₁-x₂)) := by congr 1 <;> ring
      _ = (u*(y₁-y₂))/(x₁-x₂) := mul_div_mul_left _ _ (pow_ne_zero 2 hu)
      _ = u*((y₁-y₂)/(x₁-x₂)) := by ring

#print axioms true_scaled_slope
end
end GPT6TrueTwistScale
