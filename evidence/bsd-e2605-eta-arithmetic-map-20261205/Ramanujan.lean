import DegreeSix
import Mathlib.NumberTheory.ModularForms.Derivative
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
/-! Genuine level-one Ramanujan differential identities, including the cusp argument. -/
namespace BSDArith
open Complex Filter UpperHalfPlane ModularForm ModularFormClass EisensteinSeries MatrixGroups Derivative SlashInvariantFormClass
open scoped Topology Manifold ModularForm MatrixGroups
noncomputable section
open Function Metric
open scoped NNReal ENNReal
set_option maxHeartbeats 8000000
private lemma qsum_punctured {f : ℍ → ℂ} (hh : 0 < h) {c : ℕ → ℂ}
    (hf : ∀ (τ : ℍ), HasSum (fun m ↦ c m • Periodic.qParam h τ ^ m) (f τ)) {q : ℂ} (hq : ‖q‖ < 1)
    (hq1 : q ≠ 0) : HasSum (fun m ↦ c m • q ^ m) (cuspFunction h f q) := by
  have h1 := Periodic.im_invQParam_pos_of_norm_lt_one hh hq hq1
  let τ : ℍ := ⟨Periodic.invQParam h q, h1⟩
  have h2 := (Periodic.cuspFunction_eq_of_nonzero h (f ∘ ofComplex) hq1)
  have : cuspFunction h f q = f τ := by simpa [UpperHalfPlane.ofComplex_apply_of_im_pos h1]
    using! h2
  grind [hf τ, Periodic.qParam_right_inv]

private lemma qsum_powerSeries {f : ℍ → ℂ} (hh : 0 < h) {c : ℕ → ℂ}
    (hf : ∀ τ : ℍ, HasSum (fun m : ℕ ↦ (c m) • Periodic.qParam h τ ^ m) (f τ)) :
    HasFPowerSeriesOnBall (update (cuspFunction h f) 0 (c 0)) (.ofScalars ℂ c) 0 1 := by
  constructor
  · refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
    rcases eq_or_ne r 0 with rfl | hr'
    · simp
    · lift r to NNReal using hr.ne_top
      let : FiniteDimensional ℝ ℂ := basisOneI.finiteDimensional_of_finite
      apply FormalMultilinearSeries.le_radius_of_summable
      simpa [smul_eq_mul, norm_mul, mul_comm, mul_left_comm, mul_assoc] using
        (qsum_punctured hh hf (q := r) (by simpa using hr)
          (mod_cast hr')).summable.norm
  · simp
  · intro y hy
    rw [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one, mem_ball_zero_iff] at hy
    rcases eq_or_ne y 0 with rfl | hy'
    · simpa +contextual [zero_pow_eq] using hasSum_ite_eq 0 (c 0)
    · simpa [update_of_ne hy', mul_comm]
        using qsum_punctured hh hf hy hy'


theorem lim_of_qseries {f:UpperHalfPlane→ℂ} {c:ℕ→ℂ}
    (hf:∀ z:UpperHalfPlane, HasSum (fun n=>c n • Function.Periodic.qParam 1 z ^ n) (f z)) :
    Tendsto f atImInfty (nhds (c 0)) := by
  have he : f = fun z:UpperHalfPlane=>Function.update (cuspFunction 1 f) 0 (c 0) (Function.Periodic.qParam 1 z) := by
    funext z
    rw [Function.update_of_ne (Function.Periodic.qParam_ne_zero _)]
    exact (hf z).unique (qsum_punctured one_pos hf
      (Function.Periodic.norm_qParam_lt_one one_pos z.im_pos) (exp_ne_zero _))
  rw [he]
  simpa [Function.update_self,Function.comp_def] using
    (qsum_powerSeries one_pos hf).hasFPowerSeriesAt.continuousAt.tendsto.comp
      (qParam_tendsto_atImInfty one_pos)
theorem E2_limit : Tendsto E2 atImInfty (nhds 1) := by
  have h := lim_of_qseries (c:=fun m=>if m=0 then 1 else -24*(ArithmeticFunction.sigma 1 m:ℂ))
      (fun z=>by simpa only [Function.Periodic.qParam,ofReal_one,div_one] using hasSum_qExpansion_E2 (z:=z))
  simpa using h
theorem form_limit {k:ℤ} (f:ModularForm 𝒮ℒ k) :
    Tendsto (f:UpperHalfPlane→ℂ) atImInfty (nhds ((qExpansion 1 f).coeff 0)) := by
  apply lim_of_qseries (c:=fun n=>(qExpansion 1 f).coeff n)
  exact fun z=>UpperHalfPlane.hasSum_qExpansion one_pos
    (periodic_comp_ofComplex f one_mem_strictPeriods_SL) (holo f) (bdd_at_infty f) z
theorem D_formula {k:ℤ} (f:ModularForm 𝒮ℒ k) (z:UpperHalfPlane) :
    normalizedDerivOfComplex f z =
      Function.Periodic.qParam 1 z * deriv (cuspFunction 1 f) (Function.Periodic.qParam 1 z) := by
  let q := Function.Periodic.qParam 1 (z:ℂ)
  have hq : ‖q‖<1 := Function.Periodic.norm_qParam_lt_one one_pos z.im_pos
  have hd := ModularFormClass.differentiableAt_cuspFunction f one_pos one_mem_strictPeriods_SL hq
  have hh := hd.hasDerivAt.comp (z:ℂ) (BSDReal.qparam_deriv_h 1 z)
  have he : (fun w:ℂ=>cuspFunction 1 f (Function.Periodic.qParam 1 w)) =ᶠ[nhds (z:ℂ)] (f ∘ UpperHalfPlane.ofComplex) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    rw [Function.comp_apply,ofComplex_apply_of_im_pos hw]
    exact SlashInvariantFormClass.eq_cuspFunction f ⟨w,hw⟩ one_mem_strictPeriods_SL one_ne_zero
  have h := (hh.congr_of_eventuallyEq he.symm).deriv
  unfold normalizedDerivOfComplex
  rw [h]
  simp only [ofReal_one,div_one]
  have hn := two_pi_I_ne_zero
  field_simp
  <;> ring
theorem D_limit {k:ℤ} (f:ModularForm 𝒮ℒ k) :
    Tendsto (normalizedDerivOfComplex f) atImInfty (nhds 0) := by
  have hA := ModularFormClass.analyticAt_cuspFunction_zero f one_pos one_mem_strictPeriods_SL
  have h := (qParam_tendsto_atImInfty one_pos).mul (hA.deriv.continuousAt.tendsto.comp (qParam_tendsto_atImInfty one_pos))
  rw [zero_mul] at h
  exact h.congr (fun z=>(D_formula f z).symm)
def serreForm {k:ℤ} (f:ModularForm 𝒮ℒ k) : ModularForm 𝒮ℒ (k+2) where
  toFun := serreDerivative k f
  slash_action_eq' g hg := by
    obtain ⟨γ,rfl⟩ := hg
    exact serreDerivative_slash_invariant (holo f) (slash_action_eq f _ (by exact ⟨γ,rfl⟩))
  holo' := serreDerivative_mdifferentiable k (holo f)
  bdd_at_cusps' {c} hc := by
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    rw [serreDerivative_slash_invariant (holo f) (slash_action_eq f _ ⟨γ,rfl⟩)]
    have h := (D_limit f).sub ((E2_limit.const_mul ((k:ℂ)*12⁻¹)).mul (form_limit f))
    exact h.isBigO_one ℝ
theorem serre_limit {k:ℤ} (f:ModularForm 𝒮ℒ k) :
    Tendsto (serreForm f : UpperHalfPlane→ℂ) atImInfty
      (nhds (-((k:ℂ)*12⁻¹)*((qExpansion 1 f).coeff 0))) := by
  have h := (D_limit f).sub ((E2_limit.const_mul ((k:ℂ)*12⁻¹)).mul (form_limit f))
  convert h using 1
  · funext z
    rfl
  · ring_nf
theorem serre4 (z:UpperHalfPlane) :
    normalizedDerivOfComplex E₄ z = (E2 z*E₄ z-E₆ z)/3 := by
  let f : ModularForm 𝒮ℒ 6 := serreForm E₄
  have hn : E₆ ≠ 0 := E_ne_zero (by decide) (by decide)
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' E₆ hn).mp
    (Module.rank_eq_one_iff_finrank_eq_one.mp levelOne_weight_six_rank_one) f
  have hlim := serre_limit E₄
  have hlim' := (form_limit E₆).const_mul c
  have h0 : (qExpansion 1 (E₄:UpperHalfPlane→ℂ)).coeff 0=1 := E_qExpansion_coeff_zero (by decide) (by decide)
  have h1 : (qExpansion 1 (E₆:UpperHalfPlane→ℂ)).coeff 0=1 := E_qExpansion_coeff_zero (by decide) (by decide)
  rw [h0] at hlim
  rw [h1,mul_one] at hlim'
  have he : (fun z=>c*E₆ z)=(f:UpperHalfPlane→ℂ) := by rw [←hc]; rfl
  rw [he] at hlim'
  have hc' : c= -(1/3:ℂ) := by
    have H := tendsto_nhds_unique hlim' hlim
    norm_num at H ⊢
    linear_combination H
  have H := congrArg (fun g:ModularForm 𝒮ℒ 6=>g z) hc
  change c*E₆ z=serreDerivative 4 E₄ z at H
  rw [hc',serreDerivative_apply] at H
  linear_combination -H
#print axioms D_formula
#print axioms D_limit
#print axioms serre4
end
end BSDArith
