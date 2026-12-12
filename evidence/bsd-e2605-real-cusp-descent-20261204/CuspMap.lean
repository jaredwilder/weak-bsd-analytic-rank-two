import AllCuspPrimitive
namespace BSDReal
open Complex FearlessGeometry Filter Set Metric Matrix SpecialLinearGroup
open scoped Topology MatrixGroups
noncomputable section
set_option maxHeartbeats 6000000
theorem all_cusp_map (m:ℂ) (g:SL(2,ℤ)) :
    ∃ h:ℝ,0<h ∧ ∃ K:ℂ→ℂ, AnalyticOnNhd ℂ K (ball 0 1) ∧
      MeromorphicAt (fun q=>X 2605 (by decide) (K q)) 0 ∧
      MeromorphicAt (fun q=>Y 2605 (by decide) (K q)) 0 ∧
      ∀ z:UpperHalfPlane, phi 2605 (by decide) m (mob g z)=
        point 2605 (by decide) (K (Function.Periodic.qParam h z)) := by
  obtain ⟨h,hh,A,hA,he⟩:=all_cusp_qlog g
  let K := fun q:ℂ=>s*m*A q
  have hK : AnalyticOnNhd ℂ K (ball 0 1) := by
    intro q hq
    exact analyticAt_const.mul (hA q hq)
  have hk0 := hK 0 (mem_ball_self zero_lt_one)
  refine ⟨h,hh,K,hK,?_,?_,?_⟩
  · have H := (square.meromorphic_weierstrassP (K 0)).comp_analyticAt hk0
    exact analyticAt_const.meromorphicAt.mul H
  · have H := (square.meromorphic_derivWeierstrassP (K 0)).comp_analyticAt hk0
    exact (analyticAt_const.meromorphicAt.mul H).div analyticAt_const.meromorphicAt
  · intro z
    unfold phi FearlessGeometry.arg K
    rw [he z]
theorem all_cusp_log_limit (g:SL(2,ℤ)) :
    ∃ p:ℂ, Tendsto (fun z:UpperHalfPlane=>qlog E (mob g z)) UpperHalfPlane.atImInfty (nhds p) := by
  obtain ⟨h,hh,K,hK,he⟩:=all_cusp_qlog g
  refine ⟨K 0,?_⟩
  have H := (hK 0 (mem_ball_self zero_lt_one)).continuousAt.tendsto.comp (UpperHalfPlane.qParam_tendsto_atImInfty hh)
  exact H.congr (fun z=>(he z).symm)
theorem normalized_real_cusp_map :
    ∃ m:ℂ,m≠0 ∧ cj m=m ∧ periodOK m ∧
      (∃ z w:ℂ,0<z.im ∧ 0<w.im ∧ phi 2605 (by decide) m z≠phi 2605 (by decide) m w) ∧
      (∃! Q:ER,embReal Q=cmSum m) ∧
      (∀ g:SL(2,ℤ), ∃ h:ℝ,0<h ∧ ∃ K:ℂ→ℂ, AnalyticOnNhd ℂ K (ball 0 1) ∧
        MeromorphicAt (fun q=>X 2605 (by decide) (K q)) 0 ∧
        MeromorphicAt (fun q=>Y 2605 (by decide) (K q)) 0 ∧
        ∀ z:UpperHalfPlane, phi 2605 (by decide) m (mob g z)=
          point 2605 (by decide) (K (Function.Periodic.qParam h z))) := by
  obtain ⟨m,hm,hc,hp,hn,hr⟩:=normalized_real_cm_trace
  exact ⟨m,hm,hc,hp,hn,hr,all_cusp_map m⟩
#print axioms all_cusp_map
#print axioms all_cusp_log_limit
#print axioms normalized_real_cusp_map
end
end BSDReal
