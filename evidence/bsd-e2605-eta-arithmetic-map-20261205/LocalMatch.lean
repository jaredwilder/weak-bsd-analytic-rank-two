import PrimitiveMatch
/-! Local identification of the eta parametrization with the actual primitive. -/
namespace BSDArith
open Complex hiding eta
open UpperHalfPlane hiding I
open BSDCM ModularForm EisensteinSeries Filter Set FearlessGeometry
open scoped Topology Manifold ModularForm
noncomputable section
set_option maxHeartbeats 2000000
def a : ℂ := K*s/2
theorem a_ne : a≠0 := div_ne_zero (mul_ne_zero K_ne (scale_ne 1 (by decide))) (by norm_num)
theorem G_analytic : AnalyticOnNhd ℂ BSDTwist.G upperHalfPlaneSet := by
  apply DifferentiableOn.analyticOnNhd ?_ isOpen_upperHalfPlaneSet
  intro w hw
  exact (BSDTwist.G_deriv w hw).differentiableAt.differentiableWithinAt
def W (b w:ℂ) := a*BSDTwist.G w+b
theorem W_deriv (b:ℂ) (z:UpperHalfPlane) : HasDerivAt (W b) (a*g2 z) z :=
  ((BSDTwist.G_deriv z z.im_pos).const_mul a).add_const b
theorem W_analytic (b:ℂ) : AnalyticOnNhd ℂ (W b) upperHalfPlaneSet := by
  intro w hw
  exact (analyticAt_const.mul (G_analytic w hw)).add analyticAt_const
theorem initial_match : ∃ z:UpperHalfPlane, ∃ b:ℂ, W b z∉square.lattice ∧
    X 1 (by decide) (W b z)=Xr z ∧ Y 1 (by decide) (W b z)=Yc z ∧ Yc z≠0 := by
  obtain ⟨z,hz⟩:=exists_Fr_ne
  have hn : Yc z≠0 := by
    intro hy
    have H:=Yc_equation z
    rw [hy,zero_pow (by decide)] at H
    exact hz H.symm
  letI : (EC 1).IsElliptic := EC_elliptic 1 (by decide)
  have he : (EC 1).toAffine.Nonsingular (Xr z) (Yc z) := by
    apply WeierstrassCurve.Affine.equation_iff_nonsingular.mp
    apply ((EC 1).toAffine.equation_iff _ _).mpr
    rw [EC_eq]
    simpa [sub_eq_add_neg] using Yc_equation z
  obtain ⟨u,hu⟩:=GPT62Night.actualHom_surjective 1 (by decide) (.some (Xr z) (Yc z) he)
  change FearlessGeometry.point 1 (by decide) u = _ at hu
  have hul : u∉square.lattice := by
    intro h
    rw [(point_zero_iff 1 (by decide) u).mpr h] at hu
    cases hu
  unfold FearlessGeometry.point at hu
  rw [dif_neg hul] at hu
  simp only [WeierstrassCurve.Affine.Point.some.injEq] at hu
  have hxy:=hu
  let b:=u-a*BSDTwist.G z
  have hW : W b z=u := by unfold W b; ring
  exact ⟨z,b,by rw [hW]; exact hul, by rw [hW]; exact hxy.1, by rw [hW]; exact hxy.2,hn⟩
theorem uniform_X_ode (b:ℂ) (z:UpperHalfPlane) (hz:W b z∉square.lattice) :
    HasDerivAt (X 1 (by decide) ∘ W b) (K*g2 z*Y 1 (by decide) (W b z)) z := by
  apply ((X_derivative 1 (by decide) _ hz).comp (z:ℂ) (W_deriv b z)).congr_deriv
  unfold a
  field_simp [scale_ne 1 (by decide)]
  <;> ring
theorem uniform_Y_ode (b:ℂ) (z:UpperHalfPlane) (hz:W b z∉square.lattice) :
    HasDerivAt (Y 1 (by decide) ∘ W b) (K/2*g2 z*(3*X 1 (by decide) (W b z)^2-1)) z := by
  apply ((uniform_Y_deriv _ hz).comp (z:ℂ) (W_deriv b z)).congr_deriv
  unfold a
  field_simp [scale_ne 1 (by decide)]
  <;> ring
theorem local_match : ∃ z:UpperHalfPlane, ∃ b:ℂ,
    W b z∉square.lattice ∧
    (Xr =ᶠ[nhds (z:ℂ)] X 1 (by decide) ∘ W b) ∧
    (Yc =ᶠ[nhds (z:ℂ)] Y 1 (by decide) ∘ W b) := by
  obtain ⟨z,b,hz,hx,hy,hn⟩:=initial_match
  let U:=X 1 (by decide) ∘ W b
  let V:=Y 1 (by decide) ∘ W b
  have hU : AnalyticAt ℂ U (z:ℂ) := by
    unfold U X
    exact (analyticAt_const.mul (square.analyticOnNhd_weierstrassP _ hz)).comp (W_analytic b z z.im_pos)
  have hV : AnalyticAt ℂ V (z:ℂ) := by
    unfold V Y
    exact ((analyticAt_const.mul (square.analyticOnNhd_derivWeierstrassP _ hz)).div analyticAt_const (by norm_num)).comp (W_analytic b z z.im_pos)
  have hW := (W_analytic b z z.im_pos).continuousAt
  have hl : ∀ᶠ w in nhds (z:ℂ), W b w∉square.lattice :=
    hW (square.isClosed_lattice.isOpen_compl.mem_nhds hz)
  have hF : deriv (Xr-U) =ᶠ[nhds (z:ℂ)] (fun w=>K*g2 w)*(Yc-V) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos,hl] with w hw hwl
    let u:UpperHalfPlane:=⟨w,hw⟩
    have H := (Xr_ode u).sub (uniform_X_ode b u hwl)
    rw [H.deriv]
    simp only [Pi.mul_apply,Pi.sub_apply,U,V,Function.comp_apply]
    ring
  have hG : deriv (Yc-V) =ᶠ[nhds (z:ℂ)] (fun w=>K/2*g2 w*3*(Xr w+U w))*(Xr-U) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos,hl,(Yc_analytic z z.im_pos).continuousAt.eventually_ne hn] with w hw hwl hwy
    let u:UpperHalfPlane:=⟨w,hw⟩
    have H := (Yc_ode u hwy).sub (uniform_Y_ode b u hwl)
    rw [H.deriv]
    simp only [Pi.mul_apply,Pi.sub_apply,U,V,Function.comp_apply]
    ring
  have ha : AnalyticAt ℂ (fun w=>K*g2 w) (z:ℂ) := analyticAt_const.mul (g2_analytic z z.im_pos)
  have hb : AnalyticAt ℂ (fun w=>K/2*g2 w*3*(Xr w+U w)) (z:ℂ) := by
    exact ((analyticAt_const.mul (g2_analytic z z.im_pos)).mul analyticAt_const).mul ((Xr_analytic z z.im_pos).add hU)
  have h0 : (Xr-U) z=0 := sub_eq_zero.mpr hx.symm
  have h1 : (Yc-V) z=0 := sub_eq_zero.mpr hy.symm
  obtain ⟨h0,h1⟩:=system_unique ((Xr_analytic z z.im_pos).sub hU) ((Yc_analytic z z.im_pos).sub hV) ha hb h0 h1 hF hG
  exact ⟨z,b,hz,h0.mono (fun w h=>sub_eq_zero.mp h),h1.mono (fun w h=>sub_eq_zero.mp h)⟩
#print axioms initial_match
#print axioms local_match
end
end BSDArith
