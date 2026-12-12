import CuspPrimitiveCore
namespace BSDReal
open Complex Filter Set Metric FearlessGeometry Matrix SpecialLinearGroup ModularForm
open UpperHalfPlane hiding I
open scoped Topology MatrixGroups ModularForm Manifold Pointwise
noncomputable section
set_option maxHeartbeats 8000000
abbrev E := BSDTwist.E
def mob (g:SL(2,ℤ)) (z:ℂ) : ℂ :=
  ((g 0 0:ℂ)*z+g 0 1)/((g 1 0:ℂ)*z+g 1 1)
theorem mob_det (g:SL(2,ℤ)) : g 0 0*g 1 1-g 0 1*g 1 0=1 := by
  have H := g.property
  rw [Matrix.det_fin_two] at H
  exact H
theorem mob_coe (g:SL(2,ℤ)) (z:UpperHalfPlane) : ((g • z:UpperHalfPlane):ℂ)=mob g z := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [mob]
theorem mob_qlog_deriv (g:SL(2,ℤ)) (z:UpperHalfPlane) :
    HasDerivAt (fun w:ℂ=>qlog E (mob g w))
      (2*(Real.pi:ℂ)*I*((BSDTwist.cusp2605:UpperHalfPlane→ℂ) ∣[(2:ℤ)] g) z) (z:ℂ) := by
  have hm := PeriodConst.mob_hasDeriv (g 0 0) (g 0 1) (g 1 0) (g 1 1) (mob_det g) z z.im_pos
  have H := (qlog_deriv E (mob g z) (PeriodConst.mob_im_pos _ _ _ _ (mob_det g) z z.im_pos)).comp (z:ℂ) hm
  have he : (2*(Real.pi:ℂ)*I*FearlessUniversalFourier.disk E (Function.Periodic.qParam 1 (mob g z)))*
    (1/((g 1 0:ℂ)*(z:ℂ)+g 1 1)^2) =
    2*(Real.pi:ℂ)*I*((BSDTwist.cusp2605:UpperHalfPlane→ℂ) ∣[(2:ℤ)] g) z := by
    rw [ModularForm.SL_slash_apply]
    have heq : BSDTwist.cusp2605 (g • z) = FearlessUniversalFourier.disk E (Function.Periodic.qParam 1 ((g • z:UpperHalfPlane):ℂ)) := rfl
    rw [heq,mob_coe]
    change _ = 2*(Real.pi:ℂ)*I*(FearlessUniversalFourier.disk E (Function.Periodic.qParam 1 (mob g z))*UpperHalfPlane.denom g z^(-(2:ℤ)))
    rw [show -(2:ℤ)= -((2:ℕ):ℤ) by rfl,_root_.zpow_neg,zpow_natCast]
    have hden : UpperHalfPlane.denom g z = (g 1 0:ℂ)*(z:ℂ)+g 1 1 := by rfl
    rw [hden,one_div]
    ring
  change HasDerivAt _ _ _ at H
  rw [he] at H
  exact H
theorem all_cusp_qlog (g:SL(2,ℤ)) :
    ∃ h:ℝ,0<h ∧ ∃ K:ℂ→ℂ, AnalyticOnNhd ℂ K (ball 0 1) ∧
      ∀ z:UpperHalfPlane, qlog E (mob g z)=K (Function.Periodic.qParam h z) := by
  let Γ := Subgroup.map (mapGL ℝ) (CongruenceSubgroup.Gamma0 (BSDTwist.N:ℕ))
  let Γ' := ConjAct.toConjAct (g:GL (Fin 2) ℝ)⁻¹ • Γ
  have hAr : Γ'.IsArithmetic := by
    dsimp [Γ']
    simpa [(show Rat.castHom ℝ = algebraMap ℚ ℝ by rfl),map_inv,map_mapGL]
      using! Subgroup.IsArithmetic.conj Γ (mapGL ℚ g)⁻¹
  letI : Γ'.IsArithmetic := hAr
  let h := Γ'.strictWidthInfty
  have hh : 0<h := Γ'.strictWidthInfty_pos
  let f : CuspForm Γ' 2 := CuspForm.translate BSDTwist.cusp2605 (g:GL (Fin 2) ℝ)
  have hp := SlashInvariantFormClass.periodic_comp_ofComplex f Γ'.strictWidthInfty_mem_strictPeriods
  have hzero := CuspFormClass.zero_at_infty f
  obtain ⟨K,hK,he⟩:=cusp_primitive f h hh hp (ModularFormClass.holo f) hzero
    (fun z=>qlog E (mob g z)) (mob_qlog_deriv g)
  exact ⟨h,hh,K,hK,he⟩
#print axioms mob_qlog_deriv
#print axioms all_cusp_qlog
end
end BSDReal
