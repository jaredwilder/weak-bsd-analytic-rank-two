import EtaODE
/-! An actual affine analytic elliptic map derived from eta, with algebraic
normalization. No assumed arithmetic modular parametrization. -/
namespace BSDArith
open Complex hiding eta
open UpperHalfPlane hiding I
open BSDCM ModularForm EisensteinSeries Filter Set
open scoped Topology Manifold ModularForm
noncomputable section
set_option maxHeartbeats 10000000
def Xr (w:ℂ) := (I/8)*(eta w/eta (2*w))^12
def Br (w:ℂ) := E2 (ofComplex w)-2*E2 (ofComplex (2*w))
def Yr (w:ℂ) := Xr w * Br w / g2 w
def Fr (w:ℂ) := (Xr w)^3-Xr w
theorem Xr_square (z:UpperHalfPlane) : Xr z^2= -h z/64 := by
  unfold Xr h discriminant
  change (I/8*(eta z/eta (2*(z:ℂ)))^12)^2= -(eta z^24/eta (2*(z:ℂ))^24)/64
  rw [mul_pow,div_pow,I_sq,←pow_mul]
  ring
theorem Xr_ne (z:UpperHalfPlane) : Xr z≠0 := by
  intro H
  have hh := Xr_square z
  rw [H,zero_pow (by decide)] at hh
  exact h_ne z (by linear_combination 64*hh)
theorem Br_eq (z:UpperHalfPlane) : Br z=B z := by
  unfold Br B
  rw [ofComplex_apply_of_im_pos z.im_pos]
  have H := ofComplex_apply_of_im_pos (twice z).im_pos
  exact congrArg (fun w:UpperHalfPlane=>E2 z-2*E2 w) H
theorem Br_analytic : AnalyticOnNhd ℂ Br upperHalfPlaneSet := by
  apply DifferentiableOn.analyticOnNhd ?_ isOpen_upperHalfPlaneSet
  intro w hw
  let z:UpperHalfPlane:=⟨w,hw⟩
  have hd := UpperHalfPlane.mdifferentiableAt_iff.mp (E2_mdifferentiable z)
  have he := (UpperHalfPlane.mdifferentiableAt_iff.mp (E2_mdifferentiable (twice z))).comp w (differentiableAt_id.const_mul (2:ℂ))
  exact (hd.sub (he.const_mul 2)).differentiableWithinAt
theorem Xr_analytic : AnalyticOnNhd ℂ Xr upperHalfPlaneSet := by
  apply DifferentiableOn.analyticOnNhd ?_ isOpen_upperHalfPlaneSet
  intro w hw
  have hw2 : 0<(2*w).im := by change 0<w.im at hw; simp; linarith
  have he := (differentiableAt_eta_of_mem_upperHalfPlaneSet hw2).comp w (differentiableAt_id.const_mul (2:ℂ))
  exact ((((differentiableAt_eta_of_mem_upperHalfPlaneSet hw).div he (eta_ne_zero hw2)).pow 12).const_mul (I/8)).differentiableWithinAt
theorem g2_analytic : AnalyticOnNhd ℂ g2 upperHalfPlaneSet := by
  apply DifferentiableOn.analyticOnNhd ?_ isOpen_upperHalfPlaneSet
  intro w hw
  have hw2 : 0<(2*w).im := by change 0<w.im at hw; simp; linarith
  have he := (differentiableAt_eta_of_mem_upperHalfPlaneSet hw2).comp w (differentiableAt_id.const_mul (2:ℂ))
  exact (((differentiableAt_eta_of_mem_upperHalfPlaneSet hw).pow 2).mul (he.pow 2)).differentiableWithinAt
theorem Yr_analytic : AnalyticOnNhd ℂ Yr upperHalfPlaneSet := by
  intro w hw
  exact ((Xr_analytic w hw).mul (Br_analytic w hw)).div (g2_analytic w hw) (g2_nonzero ⟨w,hw⟩)
theorem Fr_analytic : AnalyticOnNhd ℂ Fr upperHalfPlaneSet := by
  intro w hw
  exact ((Xr_analytic w hw).pow 3).sub (Xr_analytic w hw)
#print axioms Xr_square
#print axioms Yr_analytic
end
end BSDArith
