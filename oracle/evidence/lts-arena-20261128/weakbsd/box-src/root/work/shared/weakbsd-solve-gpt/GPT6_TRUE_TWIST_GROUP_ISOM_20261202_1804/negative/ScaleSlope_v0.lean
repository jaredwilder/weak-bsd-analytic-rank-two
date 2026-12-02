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
      change u^3*y₁≠ -(u^3*y₂)
      exact fun he => hy ((scaled_neg_iff u hu y₁ y₂).mp he)
    have hyT:y₁≠(W b).negY x₂ y₂ := by
      simpa [W,curve,Affine.negY] using hy
    rw [Affine.slope_of_Y_ne hxS hyS,Affine.slope_of_Y_ne hx hyT]
    simp only [W,curve,Affine.negY] at *
    have hy1:y₁≠0 := by
      intro h; apply hy
      rw [h] at *
      have hYeq: y₂ = 0 := by
        have he := (by simpa using hyT : y₁≠ -y₂)
        -- No need for y2: tangent denominator uses y1, and y1 can be 0
        exact False.elim (he (by simpa [h] using (show (0:K)=0 by rfl)))
      simp [h,hYeq]
    field_simp [hu, hy1]
    ring
  · have hxS:u^2*x₁≠u^2*x₂ := by
      intro h; exact hx ((scaled_x_eq_iff u hu x₁ x₂).mp h)
    rw [Affine.slope_of_X_ne hxS, Affine.slope_of_X_ne hx]
    field_simp [hu,sub_ne_zero.mpr hx]
    ring

#print axioms true_scaled_slope
end
end GPT6TrueTwistScale
