import E34RankComparison
import FearlessSquarefreeMoments
import FearlessParityMomentHalf
open Complex MeasureTheory Set FearlessEvenFE E34Local2 FearlessUniversalMellin
namespace E34Moment
noncomputable def C : ℝ := 2*Real.pi/136
noncomputable def a (k : ℕ) : ℝ := ((FearlessSquarefreeCoeff.EnQ 34).LFunction (k+1) : ℝ)
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
noncomputable def f (t : ℝ) : ℝ := ∑' k : ℕ, a k * Real.exp (-(C*(k+1)*t))
theorem f_cast (t : ℝ) : (f t : ℂ) = E34Fricke.F t := by
  unfold f E34Fricke.F heat
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro k
  unfold a C
  rw [Complex.ofReal_mul]
  congr 1
  congr 1
  ring
theorem f_re (t : ℝ) : (E34Fricke.F t).re = f t := by
  rw [← f_cast, Complex.ofReal_re]
theorem rapid : FearlessJet.Rapid E34Fricke.F := by
  let scale : ℝ := 2*136
  have hp : 0 < scale := by norm_num [scale]
  let P (i : ℤ × ℤ) := cmFEPairS
    ((((i.2:ℝ)/136):ℝ):UnitAddCircle) ((((i.1:ℝ)/136):ℝ):UnitAddCircle) scale scale hp hp
  have hP (i : ℤ × ℤ) : FearlessJet.Rapid (P i).f :=
    FearlessClaudeJet.pair_rapid (P i) rfl rfl
  have hsum := FearlessSquarefreeMoments.rapid_sum (FearlessEvenFE.famS 34)
    (fun i t => (trueCMWeight136 i:ℂ)*(P i).f t)
    (fun i _ => FearlessSquarefreeMoments.rapid_mul _ (hP i) _)
  have hc := FearlessSquarefreeMoments.rapid_mul _ hsum (136:ℂ)
  apply FearlessSquarefreeMoments.rapid_congr_positive _ _ hc
  intro t ht
  have h := true_E34_CM_theta_is_actual_HasseWeil_heat (x:=t/136) (by positivity)
  have he : 2*(136:ℝ)^2*(t/136) = scale*t := by unfold scale; ring
  rw [he] at h
  change (136:ℂ) * trueCMTheta136 (scale*t) = E34Fricke.F t
  exact h
theorem moment_integrable (j : ℕ) : IntegrableOn (fun t => Real.log t ^ j * f t) (Ioi 0) := by
  have hr := FearlessJet.jet_rapid E34Fricke.F rapid j
  have hi := mellinConvergent_of_isBigO_rpow (s:=1) hr.1 (hr.2.1 2) (by norm_num) (hr.2.2 0) (by norm_num)
  unfold MellinConvergent at hi
  simp only [sub_self,cpow_zero,one_smul,FearlessJet.jet_power] at hi
  have h := Complex.reCLM.integrable_comp hi
  simpa [f_re,IntegrableOn,smul_eq_mul,← Complex.ofReal_pow] using h
theorem real_FE (t : ℝ) (ht : 0<t) : f (1/t) = t^2*f t := by
  have h := congrArg Complex.re (E34Fricke.F_inv t ht)
  simpa [f_re,one_div,← Complex.ofReal_pow,Complex.mul_re] using h
theorem second_jet : iteratedDeriv 2 (mellin E34Fricke.F) 1 =
    ((2 * ∫ t in Ioi (1:ℝ), Real.log t ^ 2 * f t : ℝ):ℂ) := by
  rw [FearlessJet.central_jet _ rapid]
  have h : (fun t : ℝ => Real.log t ^ 2 • E34Fricke.F t) =
      fun t => ((Real.log t ^ 2 * f t : ℝ):ℂ) := by
    funext t
    rw [Complex.ofReal_mul,f_cast]
    simp [smul_eq_mul]
  rw [h,integral_complex_ofReal,FearlessParityMomentHalf.parity_moment_half 2 f]
  · intro x hx; rw [real_FE x hx]; norm_num
  · exact moment_integrable 2
theorem weakBSD_of_positive_moment
    (h : 0 < ∫ t in Ioi (1:ℝ), Real.log t ^ 2 * f t) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (FearlessSquarefreeCoeff.EnQ 34).toAffine := by
  have h2 : iteratedDeriv 2 (mellin E34Fricke.F) 1 ≠ 0 := by
    rw [second_jet]; exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hd := E34Fricke.completed_entire.analyticAt 1
  have ho : analyticOrderAt (mellin E34Fricke.F) 1 = 2 := by
    apply (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hd).mpr
    refine ⟨?_,h2⟩
    intro j hj
    interval_cases j
    · rw [iteratedDeriv_zero,E34Lower.scale,E34Lower.H_zero,mul_zero]
    · rw [iteratedDeriv_one,E34Fricke.completed_deriv_zero]
  let G := fun s : ℂ => Gnorm (Complex.log (((2*Real.pi:ℝ):ℂ))) s / E34Lower.A s
  have hA : Differentiable ℂ E34Lower.A := by
    unfold E34Lower.A
    exact differentiable_id.neg.const_cpow (Or.inl (by norm_num))
  have hAn (s : ℂ) : E34Lower.A s ≠ 0 := by
    unfold E34Lower.A
    rw [Complex.cpow_def_of_ne_zero (by norm_num)]
    exact Complex.exp_ne_zero _
  have hG : Differentiable ℂ G := (Gnorm_differentiable _).div hA hAn
  have hG1 : G 1 ≠ 0 := div_ne_zero (Gnorm_one_ne_zero _) (hAn 1)
  have he : actualE34AnalyticL = G * mellin E34Fricke.F := by
    funext s
    rw [Pi.mul_apply,E34Lower.scale]
    change E34Lower.H s * Gnorm _ s = (Gnorm _ s / E34Lower.A s) * (E34Lower.A s * E34Lower.H s)
    field_simp [hAn s]
  refine ⟨actualE34AnalyticL,true_E34_actual_HasseWeil_has_analytic_continuation.hasMeromorphicContinuation,?_⟩
  rw [he,meromorphicOrderAt_mul_of_ne_zero (hG.analyticAt 1) hG1,hd.meromorphicOrderAt_eq,ho,
    E34ComplexPeriod.true_original_E34_analytic_model_algebraic_rank_two]
  rfl
#print axioms rapid
#print axioms second_jet
#print axioms weakBSD_of_positive_moment
end E34Moment
