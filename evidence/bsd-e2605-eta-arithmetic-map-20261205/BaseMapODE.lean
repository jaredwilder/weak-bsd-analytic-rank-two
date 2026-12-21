import BaseMapPower
/-! Global analytic normalization of the low-level map. -/
namespace BSDArith
open Complex hiding eta
open UpperHalfPlane hiding I
open BSDCM ModularForm EisensteinSeries Filter Set
open scoped Topology Manifold ModularForm
noncomputable section
set_option maxHeartbeats 800000
theorem twice_tendsto : Tendsto twice atImInfty atImInfty := by
  unfold atImInfty
  apply tendsto_comap_iff.mpr
  have H := (tendsto_comap (f:=UpperHalfPlane.im) (x:=atTop)).const_mul_atTop (show (0:ℝ)<2 by norm_num)
  apply H.congr
  intro z
  simp [Function.comp_def,twice,Complex.mul_im]
theorem B_limit : Tendsto B atImInfty (nhds (-1)) := by
  have H := E2_limit.sub ((E2_limit.comp twice_tendsto).const_mul (2:ℂ))
  change Tendsto B atImInfty (nhds (-1))
  convert H using 1
  · rfl
  · norm_num
theorem exists_Fr_ne : ∃ z:UpperHalfPlane,Fr z≠0 := by
  obtain ⟨z,hz⟩ := (B_limit.eventually_ne (by norm_num : (-1:ℂ)≠0)).exists
  refine ⟨z,?_⟩
  intro hh
  unfold Fr at hh
  have he : Xr z*(Xr z^2-1)=0 := by linear_combination hh
  have he' := (mul_eq_zero.mp he).resolve_left (Xr_ne z)
  have hX := Xr_square z
  have hh' : h z+64=0 := by linear_combination 64*hX-64*he'
  have H := B_six z
  rw [hh',zero_pow (by decide),mul_zero] at H
  exact (mul_ne_zero (pow_ne_zero _ hz) (h_ne z)) H
theorem exists_cubic_normalization : ∃ c:ℂ, c^6= -(262144:ℂ) ∧
    ∀ z:UpperHalfPlane, Yr z^2=c*Fr z := by
  obtain ⟨z,hz⟩:=exists_Fr_ne
  let r : ℂ→ℂ := fun w=>Yr w^2/Fr w
  let c := r z
  have hc : c^6= -(262144:ℂ) := by
    unfold c r
    rw [div_pow,Yr_power, mul_div_cancel_right₀ _ (pow_ne_zero _ hz)]
  have hcne : c≠0 := by intro hh; rw [hh,zero_pow (by decide)] at hc; norm_num at hc
  have hr := ((Yr_analytic z z.im_pos).pow 2).div (Fr_analytic z z.im_pos) hz
  let p : ℂ→ℂ := fun w=>r w^5+r w^4*c+r w^3*c^2+r w^2*c^3+r w*c^4+c^5
  have hp : ContinuousAt p (z:ℂ) := by
    unfold p
    have hrc : ContinuousAt r (z:ℂ) := hr.continuousAt
    fun_prop
  have hp0 : p z≠0 := by
    have he : p z=6*c^5 := by change c^5+c^4*c+c^3*c^2+c^2*c^3+c*c^4+c^5=_; ring
    rw [he]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hcne)
  have hlocal : (fun w=>Yr w^2) =ᶠ[nhds (z:ℂ)] (fun w=>c*Fr w) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos, (Fr_analytic z z.im_pos).continuousAt.eventually_ne hz, hp.eventually_ne hp0] with w hw hf hp
    let u:UpperHalfPlane:=⟨w,hw⟩
    have H := Yr_power u
    change (Yr w^2)^6= -(262144:ℂ)*(Fr w)^6 at H
    have H' : r w^6=c^6 := by
      unfold r
      rw [div_pow,H,hc,mul_div_cancel_right₀ _ (pow_ne_zero _ hf)]
    have H'' : (r w-c)*p w=0 := by unfold p; linear_combination H'
    have he := sub_eq_zero.mp ((mul_eq_zero.mp H'').resolve_right hp)
    exact (div_eq_iff hf).mp he
  refine ⟨c,hc,fun w=>?_⟩
  exact ((Yr_analytic.pow 2).eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_const.mul Fr_analytic) (convex_halfSpace_im_gt 0).isPreconnected z.im_pos hlocal) w.im_pos
#print axioms Xr_square
#print axioms Yr_power
#print axioms exists_cubic_normalization
end
end BSDArith
