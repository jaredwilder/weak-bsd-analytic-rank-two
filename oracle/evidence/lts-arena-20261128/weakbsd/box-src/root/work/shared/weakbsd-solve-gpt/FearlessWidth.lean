import FormalConjectures.Wikipedia.ModularityConjecture
import Mathlib
/-! Width normalization: Gamma0(N) has width one at infinity, not N.
Check the published normalization independently, without using its admitted theorem. -/
namespace FearlessWidth
set_option backward.isDefEq.respectTransparency false
open Complex UpperHalfPlane Filter Function
open scoped Real CongruenceSubgroup Topology MatrixGroups
open CongruenceSubgroup

theorem qParam_pow_width (N : ℕ) (hN : 0 < N) (z : ℂ) :
    Periodic.qParam N z ^ N = Periodic.qParam 1 z := by
  rw [Periodic.qParam, Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  have h : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp [h]
  <;> ring

theorem wrong_width_coeff_one (N : ℕ) (hN : 1 < N)
    (f : CuspForm (Gamma0 N) 2) :
    (qExpansion N f).coeff 1 = 0 := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have hper1 : (1:ℝ) ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [strictPeriods_Gamma0]
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨1,by simp⟩
  have hperN : (N:ℝ) ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [strictPeriods_Gamma0]
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨N,by simp⟩
  have h1 := ModularFormClass.analyticAt_cuspFunction_zero f (h := 1) zero_lt_one hper1
  have h2 := ModularFormClass.analyticAt_cuspFunction_zero f (h := (N:ℝ)) hn hperN
  have he : cuspFunction N f =ᶠ[𝓝 (0:ℂ)] fun z => cuspFunction 1 f (z^N) := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) zero_lt_one] with z hz
    by_cases hz0 : z = 0
    · subst z
      rw [zero_pow (by omega : N ≠ 0)]
      rw [cuspFunction_apply_zero hn h2 (SlashInvariantFormClass.periodic_comp_ofComplex f hperN),
        cuspFunction_apply_zero zero_lt_one h1 (SlashInvariantFormClass.periodic_comp_ofComplex f hper1)]
    · have hnorm : ‖z‖ < 1 := by simpa [Metric.mem_ball,dist_zero_right] using hz
      let τ : UpperHalfPlane := ⟨Periodic.invQParam N z,Periodic.im_invQParam_pos_of_norm_lt_one hn hnorm hz0⟩
      have hq : Periodic.qParam N (τ:ℂ) = z := Periodic.qParam_right_inv hn.ne' hz0
      have hq1 : Periodic.qParam 1 (τ:ℂ) = z^N := by
        rw [← qParam_pow_width N (by omega) (τ:ℂ),hq]
      rw [← hq, SlashInvariantFormClass.eq_cuspFunction f τ hperN hn.ne']
      rw [hq, ← hq1]
      exact (SlashInvariantFormClass.eq_cuspFunction f τ hper1 one_ne_zero).symm
  let g : ℂ → ℂ := fun z => z^N
  have hd0 : HasDerivAt g 0 0 := by
    have h := hasDerivAt_pow N (0:ℂ)
    simpa [g,zero_pow (show N-1 ≠ 0 by omega)] using h
  have hh : DifferentiableAt ℂ (cuspFunction 1 f) (g 0) := by
    simpa only [g,zero_pow (show N ≠ 0 by omega)] using h1.differentiableAt
  have hd : deriv (cuspFunction 1 f ∘ g) 0 = 0 := by
    rw [deriv_comp 0 (h := g) hh hd0.differentiableAt,hd0.deriv,mul_zero]
  have he' : cuspFunction N f =ᶠ[𝓝 (0:ℂ)] cuspFunction 1 f ∘ g := he
  rw [qExpansion_coeff,iteratedDeriv_one,he'.deriv_eq,hd]
  simp

theorem published_normalization_forces_level_one (N : ℕ+) (f : CuspForm (Gamma0 N) 2)
    (hf : ModularityConjecture.IsNormalisedEigenform f) : (N:ℕ) = 1 := by
  by_contra hn
  have hN : 1 < (N:ℕ) := by have := N.pos; omega
  have h := wrong_width_coeff_one N hN f
  have h1 := hf.1
  unfold ModularityConjecture.modularFormAn at h1
  rw [h] at h1
  norm_num at h1

theorem gamma0_one_eq_SL :
    (Gamma0 1 : Subgroup (GL (Fin 2) ℝ)) = 𝒮ℒ := by
  have h : Gamma0 1 = CongruenceSubgroup.Gamma 1 := by
    ext x
    simp [Gamma_one_top, eq_iff_true_of_subsingleton]
  rw [h]
  exact Gamma_one_coe_eq_SL

theorem no_level_one_normalized (f : CuspForm (Gamma0 1) 2) :
    ¬ ModularityConjecture.IsNormalisedEigenform f := by
  intro hf
  have hzgen (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.HasDetOne]
      (he : Γ = 𝒮ℒ) (g : CuspForm Γ 2) : g = 0 := by
    subst Γ
    exact (rank_zero_iff_forall_zero.mp
      (CuspForm.rank_eq_zero_of_weight_lt_twelve (k := 2) (by norm_num))) g
  have hz : f = 0 := hzgen _ gamma0_one_eq_SL f
  have h1 := hf.1
  unfold ModularityConjecture.modularFormAn at h1
  rw [hz] at h1
  change (qExpansion 1 (0 : UpperHalfPlane → ℂ)).coeff 1 = 1 at h1
  rw [UpperHalfPlane.qExpansion_zero] at h1
  simp at h1

theorem no_published_normalized_weight_two (N : ℕ+) (f : CuspForm (Gamma0 N) 2) :
    ¬ ModularityConjecture.IsNormalisedEigenform f := by
  intro hf
  have hn := published_normalization_forces_level_one N f hf
  have hN : N = 1 := by exact_mod_cast hn
  subst N
  exact no_level_one_normalized f hf

theorem published_modularity_false (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ¬ ModularityConjecture.modularityConjecture E := by
  rintro ⟨N,f,hf,hp⟩
  exact no_published_normalized_weight_two N f hf

#print axioms qParam_pow_width
#print axioms wrong_width_coeff_one
#print axioms published_normalization_forces_level_one
#print axioms gamma0_one_eq_SL
#print axioms no_level_one_normalized
#print axioms no_published_normalized_weight_two
#print axioms published_modularity_false
end FearlessWidth
