import NativeTwist
namespace BSDTwist
open Complex DirichletCharacter GPT6HardGZK UpperHalfPlane Matrix SpecialLinearGroup
open scoped MatrixGroups ModularForm
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

def N : ℕ+ := ⟨217152800,by decide⟩
abbrev E := FearlessSquarefreeAnalytic.W 2605

theorem actual_slash : BSDNative.SlashLaw E N := by
  intro g hg
  obtain ⟨γ,hγ,rfl⟩ := Subgroup.mem_map.mp hg
  funext z
  change (BSDNative.F E ∣[(2:ℤ)] γ) z = BSDNative.F E z
  rw [ModularForm.slash_action_eq'_iff]
  have hd : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have hh := γ.property
    rw [Matrix.det_fin_two] at hh
    exact hh
  have hc : (217152800:ℤ) ∣ γ 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (CongruenceSubgroup.Gamma0_mem.mp hγ)
  have he : ((γ • z : UpperHalfPlane):ℂ) =
      ((γ 0 0:ℂ)*(z:ℂ)+γ 0 1)/((γ 1 0:ℂ)*(z:ℂ)+γ 1 1) := by
    rw [MulAction.compHom_smul_def,coe_smul_of_det_pos (by simp)]
    simp [num,denom]
  have him : 0<(((γ 0 0:ℂ)*(z:ℂ)+γ 0 1)/((γ 1 0:ℂ)*(z:ℂ)+γ 1 1)).im := by
    rw [←he]
    exact (γ • z).im_pos
  have h:=native_transform (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) hd hc z z.im_pos him
  rw [←he] at h
  rw [show (2:ℤ)=(2:ℕ) by rfl,zpow_natCast]
  exact h

theorem E_elliptic : E.IsElliptic := by
  unfold E FearlessSquarefreeAnalytic.W FearlessSquarefreeCoeff.EnQ
  rw [WeierstrassCurve.isElliptic_iff]
  norm_num [WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]

def cusp2605 : CuspForm (CongruenceSubgroup.Gamma0 (N:ℕ)) 2 :=
  letI : E.IsElliptic := E_elliptic
  BSDNative.nativeCusp E N actual_slash

theorem cusp_coeff (n:ℕ) : (qExpansion 1 (cusp2605 : UpperHalfPlane→ℂ)).coeff n = (E.LFunction n:ℂ) := by
  letI : E.IsElliptic := E_elliptic
  exact BSDNative.native_coeff E N actual_slash n

theorem cusp_continuation : HasseWeil.HasAnalyticContinuation E.toAffine (ModularForm.L (by norm_num : (0:ℤ)<2) cusp2605) := by
  letI : E.toAffine.IsElliptic := E_elliptic
  exact BSDNative.entire_of_slashLaw E.toAffine N actual_slash

#print axioms actual_slash
#print axioms cusp2605
#print axioms cusp_coeff
#print axioms cusp_continuation
end
end BSDTwist
