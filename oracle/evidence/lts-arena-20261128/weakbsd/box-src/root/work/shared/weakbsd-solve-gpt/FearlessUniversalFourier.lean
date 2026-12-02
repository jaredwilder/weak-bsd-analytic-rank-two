import FearlessUniversalCuspHeat
/-! Construction of the actual elliptic Fourier function on the upper
half plane. No assumption of modularity or BSD in the analytic construction. -/
namespace FearlessUniversalFourier
open Complex UpperHalfPlane Filter Set Asymptotics MeasureTheory
open scoped Topology Manifold ModularForm CongruenceSubgroup
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
noncomputable def a (E : WeierstrassCurve ℚ) (n : ℕ) : ℂ := E.LFunction n
noncomputable def p (E : WeierstrassCurve ℚ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (a E)
noncomputable def disk (E : WeierstrassCurve ℚ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, a E n * z^n
noncomputable def fourier (E : WeierstrassCurve ℚ) (z : ℍ) : ℂ :=
  disk E (Function.Periodic.qParam 1 (z:ℂ))

theorem summable_disk (E : WeierstrassCurve ℚ) (z : ℂ) (hz : ‖z‖<1) :
    Summable (fun n : ℕ => a E n*z^n) := by
  apply Summable.of_norm
  have hn : ‖‖z‖‖ < 1 := by simpa [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg z)] using hz
  have h := summable_pow_mul_geometric_of_norm_lt_one 2 hn
  refine h.of_nonneg_of_le (fun _=>norm_nonneg _) (fun n=>?_ )
  rw [norm_mul,norm_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [a,Complex.norm_intCast]
  exact FearlessGlobal.elliptic_coefficient_bound E n

theorem radius_ge_one (E : WeierstrassCurve ℚ) : 1 ≤ (p E).radius := by
  refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
  lift r to NNReal using hr.ne_top
  apply FormalMultilinearSeries.le_radius_of_summable
  simp only [p,FormalMultilinearSeries.ofScalars_norm]
  have hr' : ‖((r:ℝ):ℂ)‖ < 1 := by simpa using hr
  have h := (summable_disk E (r:ℝ) hr').norm
  simpa [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg r.coe_nonneg] using h

theorem disk_eq_sum (E : WeierstrassCurve ℚ) :
    disk E = (p E).sum := by
  funext z
  unfold disk p FormalMultilinearSeries.sum
  simp only [FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul]

theorem disk_diff (E : WeierstrassCurve ℚ) {z : ℂ} (hz : ‖z‖<1) :
    DifferentiableAt ℂ (disk E) z := by
  rw [disk_eq_sum]
  have h := (p E).hasFPowerSeriesOnBall (lt_of_lt_of_le zero_lt_one (radius_ge_one E))
  apply (h.analyticOnNhd z ?_).differentiableAt
  have hmem : z ∈ Metric.eball (0:ℂ) 1 := by
    rw [← ENNReal.coe_one,Metric.eball_coe,NNReal.coe_one,mem_ball_zero_iff]
    exact hz
  exact Metric.eball_subset_eball (radius_ge_one E) hmem

theorem disk_zero (E : WeierstrassCurve ℚ) : disk E 0 = 0 := by
  unfold disk
  have h : (fun n : ℕ => a E n * (0:ℂ)^n) = 0 := by
    funext n
    cases n <;> simp [a]
  rw [h]; exact tsum_zero

theorem holomorphic (E : WeierstrassCurve ℚ) : MDiff (fourier E) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  intro z hz
  have hq : ‖Function.Periodic.qParam 1 z‖<1 :=
    Function.Periodic.norm_qParam_lt_one (by norm_num) hz
  have hd : DifferentiableAt ℂ (Function.Periodic.qParam 1) z := by
    unfold Function.Periodic.qParam
    fun_prop
  have h := (disk_diff E hq).comp z hd
  refine h.differentiableWithinAt.congr (fun w hw=>?_) ?_
  · simp [fourier,Function.comp_def,UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  · simp [fourier,Function.comp_def,UpperHalfPlane.ofComplex_apply_of_im_pos hz]

theorem vanish_infinity (E : WeierstrassCurve ℚ) : UpperHalfPlane.IsZeroAtImInfty (fourier E) := by
  unfold UpperHalfPlane.IsZeroAtImInfty
  have ht := UpperHalfPlane.qParam_tendsto_atImInfty (h:=1) (by norm_num)
  have hc : ContinuousAt (disk E) 0 := (disk_diff E (z:=0) (by simp)).continuousAt
  have hh := hc.tendsto.comp ht
  rw [disk_zero] at hh
  exact hh

theorem period_one (E : WeierstrassCurve ℚ) (z : ℂ) (hz : 0<z.im) :
    fourier E (ofComplex (z+1)) = fourier E (ofComplex z) := by
  have hz1 : 0 < (z+1).im := by simpa using hz
  unfold fourier
  simp only [ofComplex_apply_of_im_pos hz,ofComplex_apply_of_im_pos hz1]
  congr 1
  unfold Function.Periodic.qParam
  push_cast
  rw [show 2*Real.pi*Complex.I*(z+1)/1 = 2*Real.pi*Complex.I*z/1 + 2*Real.pi*Complex.I by ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem coeff_match_of_cusp (E : WeierstrassCurve ℚ) (N:ℕ) [NeZero N]
    (f : CuspForm (CongruenceSubgroup.Gamma0 N) 2)
    (hf : ∀ z:ℍ, f z = fourier E z) :
    ∀ n : ℕ, (qExpansion 1 f).coeff n = a E n := by
  have hw : (CongruenceSubgroup.Gamma0 N).strictWidthInfty = 1 :=
    CongruenceSubgroup.strictWidthInfty_Gamma0 N
  have hp : (1:ℝ) ∈ (CongruenceSubgroup.Gamma0 N).strictPeriods := by
    rw [← hw]
    exact (CongruenceSubgroup.Gamma0 N).strictWidthInfty_mem_strictPeriods
  have h : ∀ z:ℍ, HasSum (fun n : ℕ => a E n • Function.Periodic.qParam 1 (z:ℂ)^n) (f z) := by
    intro z
    rw [hf]
    exact (summable_disk E _ (Function.Periodic.norm_qParam_lt_one (by norm_num) z.im_pos)).hasSum
  have hfs := UpperHalfPlane.hasFPowerSeriesOnBall_cuspFunction (by norm_num : (0:ℝ)<1)
      (ModularFormClass.analyticAt_cuspFunction_zero f (by norm_num) hp) h
  have hq : ∀ z:ℍ, HasSum (fun n : ℕ => (qExpansion 1 f).coeff n • Function.Periodic.qParam 1 (z:ℂ)^n) (f z) := by
    intro z
    simpa [smul_eq_mul] using ModularForm.hasSum_qExpansion f (by norm_num : (0:ℝ)<1) hp z
  have hfs' := UpperHalfPlane.hasFPowerSeriesOnBall_cuspFunction (by norm_num : (0:ℝ)<1)
      (ModularFormClass.analyticAt_cuspFunction_zero f (by norm_num) hp) hq
  have he := hfs'.hasFPowerSeriesAt.eq_formalMultilinearSeries hfs.hasFPowerSeriesAt
  intro n
  have he' := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff n) he
  simpa only [FormalMultilinearSeries.coeff_ofScalars] using he'

#print axioms radius_ge_one
#print axioms holomorphic
#print axioms vanish_infinity
#print axioms period_one
#print axioms coeff_match_of_cusp
end FearlessUniversalFourier
