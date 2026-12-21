import BaseMapCore
/-! Polynomial differential identity on the candidate elliptic coordinates. -/
namespace BSDArith
open Complex hiding eta
open UpperHalfPlane hiding I
open BSDCM ModularForm EisensteinSeries Filter Set
open scoped Topology Manifold ModularForm
noncomputable section
set_option maxHeartbeats 400000
theorem power_core (x b g:ℂ)
    (H:b^12*(-64*x^2)^3=g^12*(-64*x^2+64)^6) :
    (x*b)^12= -(262144:ℂ)*(x^3-x)^6*g^12 := by
  linear_combination -(x^6/262144)*H
theorem Yr_power (z:UpperHalfPlane) : (Yr z^2)^6= -(262144:ℂ)*(Fr z)^6 := by
  have H := B_twelve z
  have hx := Xr_square z
  have he : h z= -64*Xr z^2 := by linear_combination 64*hx
  rw [he] at H
  have H' := power_core (Xr z) (B z) (g2 z) H
  unfold Yr Fr
  rw [Br_eq,←pow_mul,div_pow,H']
  rw [mul_div_cancel_right₀ _ (pow_ne_zero 12 (g2_nonzero z))]
#print axioms Yr_power
end
end BSDArith
