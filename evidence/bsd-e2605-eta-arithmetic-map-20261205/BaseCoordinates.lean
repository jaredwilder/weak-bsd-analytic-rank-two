import BaseMapODE
namespace BSDArith
open Complex hiding eta
open UpperHalfPlane hiding I
open BSDCM ModularForm EisensteinSeries Filter Set
open scoped Topology Manifold ModularForm
noncomputable section
set_option maxHeartbeats 1500000
theorem exists_d : ∃ d:ℂ, d^12= -(262144:ℂ) ∧
    ∀ z:UpperHalfPlane, (Yr z/d)^2=Fr z := by
  obtain ⟨c,hc,h⟩:=exists_cubic_normalization
  obtain ⟨d,hd⟩:=IsAlgClosed.exists_pow_nat_eq c (n:=2) (by decide)
  have hcne : c≠0 := by intro hh; rw [hh,zero_pow (by decide)] at hc; norm_num at hc
  refine ⟨d,?_,fun z=>?_⟩
  · rw [show (12:ℕ)=2*6 by decide,pow_mul,hd,hc]
  · rw [div_pow,hd,h z,mul_comm, mul_div_cancel_right₀ _ hcne]
def d : ℂ := exists_d.choose
theorem d_spec : d^12= -(262144:ℂ) := exists_d.choose_spec.1
theorem d_ne : d≠0 := by intro h; have hd:=d_spec; rw [h,zero_pow (by decide)] at hd; norm_num at hd
def Yc (z:ℂ) := Yr z/d
theorem Yc_equation (z:UpperHalfPlane) : Yc z^2=Xr z^3-Xr z := exists_d.choose_spec.2 z
theorem Xr_algebraic (z:UpperHalfPlane) (hj:IsAlgebraic ℚ (BSDCM.j (L z))) :
    IsIntegral ℚ (Xr z) := by
  apply IsIntegral.of_pow (n:=2) (by decide)
  rw [Xr_square]
  have hq : IsIntegral ℚ ((64:ℂ)⁻¹) := by simpa using BSDCM.rat_int (1/64)
  rw [div_eq_mul_inv]
  exact (h_algebraic z hj).isIntegral.neg.mul hq
theorem Yc_algebraic (z:UpperHalfPlane) (hj:IsAlgebraic ℚ (BSDCM.j (L z))) :
    IsIntegral ℚ (Yc z) := by
  apply IsIntegral.of_pow (n:=2) (by decide)
  rw [Yc_equation]
  exact ((Xr_algebraic z hj).pow 3).sub (Xr_algebraic z hj)
theorem Yc_analytic : AnalyticOnNhd ℂ Yc upperHalfPlaneSet := by
  intro z hz
  exact (Yr_analytic z hz).div analyticAt_const d_ne
theorem Xr_deriv (z:UpperHalfPlane) : HasDerivAt Xr ((Real.pi:ℂ)*I*Xr z*B z) z := by
  have H := (Xr_analytic z z.im_pos).differentiableAt.hasDerivAt
  have hh := H.pow 2
  have hloc : (fun w=>Xr w^2) =ᶠ[nhds (z:ℂ)] (fun w=> -hRaw w/64) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    exact Xr_square ⟨w,hw⟩
  have h2 := ((h_deriv z).neg.div_const 64).congr_of_eventuallyEq hloc
  have he := hh.unique h2
  have hx := Xr_square z
  change _ = _ at he
  apply H.congr_deriv
  apply (mul_left_cancel₀ (mul_ne_zero (show (2:ℂ)≠0 by norm_num) (Xr_ne z)))
  linear_combination he - (2*(Real.pi:ℂ)*I*B z)*hx
#print axioms Yc_equation
#print axioms Xr_algebraic
#print axioms Yc_algebraic
#print axioms Xr_deriv
end
end BSDArith
