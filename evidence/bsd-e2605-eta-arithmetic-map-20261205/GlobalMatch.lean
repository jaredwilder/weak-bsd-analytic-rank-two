import LocalMatch
/-! Global identification by meromorphic continuation and exclusion of poles. -/
namespace BSDArith
open Complex hiding eta
open UpperHalfPlane hiding I
open BSDCM ModularForm EisensteinSeries Filter Set FearlessGeometry
open scoped Topology Manifold ModularForm
noncomputable section
set_option maxHeartbeats 1500000
theorem mero_identity_H {f g:ℂ→ℂ} (hf:MeromorphicOn f upperHalfPlaneSet)
    (hg:MeromorphicOn g upperHalfPlaneSet) (z:UpperHalfPlane)
    (h:f =ᶠ[nhds (z:ℂ)] g) (w:UpperHalfPlane) :
    f =ᶠ[𝓝[≠] (w:ℂ)] g := by
  have hm := hf.sub hg
  have hz : meromorphicOrderAt (f-g) z=⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    filter_upwards [h.filter_mono nhdsWithin_le_nhds] with t ht
    exact sub_eq_zero.mpr ht
  have hw : meromorphicOrderAt (f-g) w=⊤ := by
    by_contra hn
    exact (hm.meromorphicOrderAt_ne_top_of_isPreconnected
      (convex_halfSpace_im_gt 0).isPreconnected w.im_pos z.im_pos hn) hz
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp hw] with t ht
  exact sub_eq_zero.mp ht
theorem global_match : ∃ b:ℂ, ∀ w:UpperHalfPlane,
    W b w∉square.lattice ∧ X 1 (by decide) (W b w)=Xr w ∧
    Y 1 (by decide) (W b w)=Yc w := by
  obtain ⟨z,b,hz,hx,hy⟩:=local_match
  have hU : MeromorphicOn (X 1 (by decide) ∘ W b) upperHalfPlaneSet := by
    intro w hw
    exact analyticAt_const.meromorphicAt.mul ((square.meromorphic_weierstrassP (W b w)).comp_analyticAt (W_analytic b w hw))
  have hV : MeromorphicOn (Y 1 (by decide) ∘ W b) upperHalfPlaneSet := by
    intro w hw
    exact (analyticAt_const.meromorphicAt.mul ((square.meromorphic_derivWeierstrassP (W b w)).comp_analyticAt (W_analytic b w hw))).div analyticAt_const.meromorphicAt
  refine ⟨b,fun w=>?_⟩
  have hxe := mero_identity_H (fun w hw=>(Xr_analytic w hw).meromorphicAt) hU z hx w
  have hye := mero_identity_H (fun w hw=>(Yc_analytic w hw).meromorphicAt) hV z hy w
  have hwl : W b w∉square.lattice := by
    intro hl
    have hD : deriv (W b) w≠0 := by
      rw [(W_deriv b w).deriv]
      exact mul_ne_zero a_ne (g2_nonzero w)
    have hwp := meromorphicOrderAt_comp_of_deriv_ne_zero (f:=square.weierstrassP) (W_analytic b w w.im_pos) hD
    rw [square.order_weierstrassP _ hl] at hwp
    have hconst : meromorphicOrderAt (fun _:ℂ=>s^2) w=0 := by
      rw [meromorphicOrderAt_const]; simp [pow_ne_zero _ (scale_ne 1 (by decide))]
    have horder : meromorphicOrderAt (X 1 (by decide) ∘ W b) w=(-2:WithTop ℤ) := by
      change meromorphicOrderAt ((fun _:ℂ=>s^2)*(square.weierstrassP ∘ W b)) w=_
      rw [meromorphicOrderAt_mul analyticAt_const.meromorphicAt ((square.meromorphic_weierstrassP (W b w)).comp_analyticAt (W_analytic b w w.im_pos)),hconst,hwp,zero_add]
    have hn := (Xr_analytic w w.im_pos).meromorphicOrderAt_nonneg
    rw [meromorphicOrderAt_congr hxe,horder] at hn
    exact (by decide : ¬ (0:WithTop ℤ) ≤ -2) hn
  have hU' : AnalyticAt ℂ (X 1 (by decide) ∘ W b) w :=
    (analyticAt_const.mul (square.analyticOnNhd_weierstrassP _ hwl)).comp (W_analytic b w w.im_pos)
  have hV' : AnalyticAt ℂ (Y 1 (by decide) ∘ W b) w :=
    ((analyticAt_const.mul (square.analyticOnNhd_derivWeierstrassP _ hwl)).div analyticAt_const (by norm_num)).comp (W_analytic b w w.im_pos)
  exact ⟨hwl,(GPT62Night.analytic_punctured_eq (Xr_analytic w w.im_pos) hU' hxe).eq_of_nhds.symm,
    (GPT62Night.analytic_punctured_eq (Yc_analytic w w.im_pos) hV' hye).eq_of_nhds.symm⟩
#print axioms global_match
end
end BSDArith
