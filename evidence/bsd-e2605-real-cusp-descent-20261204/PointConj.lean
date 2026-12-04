import UnitRotation
namespace BSDReal
open Complex FearlessGeometry WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
set_option maxHeartbeats 6000000
def conjQ : ℂ ≃ₐ[ℚ] ℂ := Complex.conjAe.restrictScalars ℚ
def conjPoint : (EC 2605).toAffine.Point →+ (EC 2605).toAffine.Point :=
  Point.map (W':=BSDTwist.E.toAffine) conjQ.toAlgHom
theorem conjQ_apply (z:ℂ) : conjQ z=cj z := rfl
theorem scale_ratio_cancel : (s/cj s)*cj s=s := div_mul_cancel₀ _ ((map_ne_zero cj).mpr (scale_ne 2605 (by decide)))
theorem X_conj (z:ℂ) : X 2605 (by decide) ((s/cj s)*cj z) = cj (X 2605 (by decide) z) := by
  unfold X
  rw [wp_unit _ _ fourth_root_ratio,map_mul,map_pow,wp_conj]
  have h : s^2*((s/cj s)^2)⁻¹=(cj s)^2 := by
    rw [div_pow,inv_div,←mul_div_assoc,mul_comm (s^2) ((cj s)^2),mul_div_cancel_right₀ _ (pow_ne_zero _ (scale_ne 2605 (by decide)))]
  rw [←mul_assoc,h]
theorem Y_conj (z:ℂ) : Y 2605 (by decide) ((s/cj s)*cj z) = cj (Y 2605 (by decide) z) := by
  unfold Y
  rw [wpd_unit _ _ fourth_root_ratio,map_div₀,map_mul,map_pow,wpd_conj,show cj (2:ℂ)=2 from map_natCast cj 2]
  have h : s^3*((s/cj s)^3)⁻¹=(cj s)^3 := by
    rw [div_pow,inv_div,←mul_div_assoc,mul_comm (s^3) ((cj s)^3),mul_div_cancel_right₀ _ (pow_ne_zero _ (scale_ne 2605 (by decide)))]
  rw [←mul_assoc,h]
theorem point_conj (z:ℂ) :
    conjPoint (point 2605 (by decide) z)=point 2605 (by decide) ((s/cj s)*cj z) := by
  classical
  have he : (s/cj s)*cj z∈square.lattice ↔ z∈square.lattice := (unit_mem_iff _ _ fourth_root_ratio).trans (lattice_conj_iff z)
  by_cases hz:z∈square.lattice
  · rw [(point_zero_iff _ _ _).mpr hz,map_zero,(point_zero_iff _ _ _).mpr (he.mpr hz)]
  · unfold point
    rw [dif_neg hz,dif_neg (mt he.mp hz)]
    unfold conjPoint
    rw [Point.map_some]
    simp only [Point.some.injEq,AlgEquiv.coe_algHom,conjQ_apply]
    exact ⟨(X_conj z).symm,(Y_conj z).symm⟩
theorem phi_conj (m:ℂ) (hm:cj m=m) (z:ℂ) :
    conjPoint (phi 2605 (by decide) m z)=phi 2605 (by decide) m (-cj z) := by
  unfold phi FearlessGeometry.arg
  rw [point_conj,qlog_conj,map_mul,map_mul,hm,←mul_assoc (s/cj s) _ _,←mul_assoc (s/cj s) _ _,scale_ratio_cancel]
theorem phi_period {m:ℂ} (hm:periodOK m) (a b c d:ℤ) (hd:a*d-b*c=1)
    (hc:(217152800:ℤ)∣c) (z:ℂ) (hz:0<z.im) :
    phi 2605 (by decide) m ((a*z+b)/(c*z+d))=phi 2605 (by decide) m z := by
  let f := GPT62Night.logMap 2605 (by decide) m
  have hl := hm a b c d hd hc z hz
  have h0 : f (qlog BSDTwist.E ((a*z+b)/(c*z+d))-qlog BSDTwist.E z)=0 :=
    (point_zero_iff _ _ _).mpr hl
  rw [map_sub,sub_eq_zero] at h0
  exact h0
#print axioms point_conj
#print axioms phi_conj
#print axioms phi_period
end
end BSDReal
