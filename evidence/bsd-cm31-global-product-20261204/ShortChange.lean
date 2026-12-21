import Ramified31
namespace BSDExcept
open BSDLift WeierstrassCurve IsDedekindDomain IsDiscreteValuationRing Polynomial
noncomputable section
set_option maxHeartbeats 400000
variable (R:Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {L:Type*} [Field L] [Algebra R L] [IsFractionRing R L]
local notation "v" => HeightOneSpectrum.valuation L (maximalIdeal R)

theorem integral_change_short (W:WeierstrassCurve L) [IsIntegral R W]
    (C:VariableChange L) [IsIntegral R (C • W)]
    (hW:v W.Δ=1) (hCW:v (C • W).Δ=1) (h2:v (2:L)=1)
    (h1:W.a₁=0) (ha2:W.a₂=0) (h3:W.a₃=0) (h6:W.a₆=0) :
    ∃ C':VariableChange R,C'.map (algebraMap R L)=C := by
  have hu:=bsdCJ_valuation_u_eq_one_of_both_unit_disc R W C hW hCW
  have hs:=bsdCJ_valuation_s_le_one R W C hu h2
  have hui : v (↑(C.u⁻¹):L)=1 := by rw [Units.val_inv_eq_inv_val,map_inv₀,hu,inv_one]
  have ht : v C.t≤1 := by
    have hh:=bsdCJ_valuation_a₃_le_one R (C • W)
    rw [variableChange_a₃,h1,h3,mul_zero,zero_add,zero_add,map_mul,map_pow,hui,one_pow,one_mul,map_mul,h2,one_mul] at hh
    exact hh
  have ha4 : v W.a₄≤1 := by rw [←integralModel_a₄_eq R W]; exact HeightOneSpectrum.valuation_le_one _ _
  have ha6 : v (C • W).a₆≤1 := by rw [←integralModel_a₆_eq R (C • W)]; exact HeightOneSpectrum.valuation_le_one _ _
  have hrel : (C • W).a₆ = (↑(C.u⁻¹):L)^6*(C.r*W.a₄+C.r^3-C.t^2) := by
    rw [variableChange_a₆,h1,ha2,h3,h6]
    ring
  rw [hrel,map_mul,map_pow,hui,one_pow,one_mul] at ha6
  have hr : v C.r≤1 := by
    by_contra hn
    have hr1 : 1<v C.r := lt_of_not_ge hn
    have hbound : v (C.r*W.a₄)≤v C.r := by
      rw [map_mul]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left ha4 zero_le
    have ht2 : v (C.t^2)≤1 := by rw [map_pow]; exact pow_le_one₀ zero_le ht
    have he : C.r^3=(C.r*W.a₄+C.r^3-C.t^2)+C.t^2-C.r*W.a₄ := by ring
    have hle : v (C.r^3)≤v C.r := by
      rw [he]
      exact (Valuation.map_sub _ _ _).trans (max_le
        ((Valuation.map_add _ _ _).trans (max_le (ha6.trans hr1.le) (ht2.trans hr1.le))) hbound)
    rw [map_pow] at hle
    exact (not_le_of_gt (show v C.r < v C.r^3 by
      simpa only [pow_one] using pow_lt_pow_right₀ hr1 (by decide : (1:ℕ)<3))) hle
  obtain ⟨u',hu'⟩:=bsdCJ_exists_unit_lift_of_valuation_eq_one R (C.u:L) hu
  obtain ⟨r',hr'⟩:=bsdCJ_exists_lift_of_valuation_le_one R C.r hr
  obtain ⟨s',hs'⟩:=bsdCJ_exists_lift_of_valuation_le_one R C.s hs
  obtain ⟨t',ht'⟩:=bsdCJ_exists_lift_of_valuation_le_one R C.t ht
  refine ⟨⟨u',r',s',t'⟩,?_⟩
  ext
  · simp [VariableChange.map,hu']
  · simp [VariableChange.map,hr']
  · simp [VariableChange.map,hs']
  · simp [VariableChange.map,ht']


#print axioms integral_change_short
end
end BSDExcept
