import RealDescent
namespace BSDReal
open Complex Filter Set Metric
open UpperHalfPlane hiding I
open scoped Topology MatrixGroups ModularForm Manifold
noncomputable section
set_option maxHeartbeats 8000000
theorem analytic_factor (f:ℂ→ℂ) (hf:DifferentiableOn ℂ f (ball 0 1)) (h0:f 0=0) :
    ∃ H:ℂ→ℂ, DifferentiableOn ℂ H (ball 0 1) ∧ ∀ z:ℂ, f z=z*H z := by
  have ha := hf.analyticAt (ball_mem_nhds (0:ℂ) zero_lt_one)
  obtain ⟨H,hH,he⟩:=ha.exists_eq_sum_add_pow_mul 1
  have hEq (z:ℂ) : f z=z*H z := by simpa [h0] using he z
  refine ⟨H,fun z hz=>?_,hEq⟩
  by_cases hn:z=0
  · subst z; exact hH.differentiableAt.differentiableWithinAt
  · have hd : DifferentiableAt ℂ f z := (hf z hz).differentiableAt (isOpen_ball.mem_nhds hz)
    have hq : DifferentiableAt ℂ (fun w=>f w/w) z := hd.div differentiableAt_id hn
    have H' : (fun w=>f w/w) =ᶠ[nhds z] H := by
      filter_upwards [isOpen_ne.mem_nhds hn] with w hw
      rw [hEq,mul_comm,mul_div_cancel_right₀ _ hw]
    exact (hq.congr_of_eventuallyEq H'.symm).differentiableWithinAt
theorem qparam_deriv_h (h:ℝ) (z:ℂ) :
    HasDerivAt (Function.Periodic.qParam h) ((2*(Real.pi:ℂ)*I/(h:ℂ))*Function.Periodic.qParam h z) z := by
  unfold Function.Periodic.qParam
  have H := (Complex.hasDerivAt_exp (2*(Real.pi:ℂ)*I*z/(h:ℂ))).comp z
    (((hasDerivAt_id z).const_mul (2*(Real.pi:ℂ)*I)).div_const (h:ℂ))
  simpa only [Function.comp_def,id_eq,mul_one,one_mul,mul_comm] using H
theorem cusp_primitive (f:UpperHalfPlane→ℂ) (h:ℝ) (hh:0<h)
    (hp:Function.Periodic (f ∘ UpperHalfPlane.ofComplex) (h:ℂ))
    (hf:MDiff f) (hzero:IsZeroAtImInfty f)
    (A:ℂ→ℂ) (hA:∀ z:UpperHalfPlane, HasDerivAt A (2*(Real.pi:ℂ)*I*f z) (z:ℂ)) :
    ∃ K:ℂ→ℂ, AnalyticOnNhd ℂ K (ball 0 1) ∧
      ∀ z:UpperHalfPlane, A z=K (Function.Periodic.qParam h z) := by
  let f0:=UpperHalfPlane.cuspFunction h f
  have hd : DifferentiableOn ℂ f0 (ball 0 1) :=
    UpperHalfPlane.differentiableOn_cuspFunction_ball hh hp hf hzero.isBoundedAtImInfty
  have hz0 : f0 0=0 := hzero.cuspFunction_apply_zero hh
  obtain ⟨H,hH,he⟩:=analytic_factor f0 hd hz0
  obtain ⟨B,hB⟩ := (hH.const_mul (h:ℂ)).isExactOn_ball
  let S : Set ℂ := {z | 0<z.im}
  have hSo : IsOpen S := isOpen_lt continuous_const Complex.continuous_im
  have hSc : IsPreconnected S := (convex_halfSpace_im_gt 0).isPreconnected
  have hg : ∀ z∈S, HasDerivAt (fun w:ℂ=>A w-B (Function.Periodic.qParam h w)) 0 z := by
    intro z hz
    let u : UpperHalfPlane := ⟨z,hz⟩
    have hq : Function.Periodic.qParam h z ∈ ball (0:ℂ) 1 :=
      mem_ball_zero_iff.mpr (Function.Periodic.norm_qParam_lt_one hh hz)
    have hB' := (hB _ hq).comp z (qparam_deriv_h h z)
    have hF : f0 (Function.Periodic.qParam h z)=f u :=
      UpperHalfPlane.eq_cuspFunction u hh.ne' hp
    have hhc : (h:ℂ)≠0 := ofReal_ne_zero.mpr hh.ne'
    have hcalc : (h:ℂ)*H (Function.Periodic.qParam h z)*
      (2*(Real.pi:ℂ)*I/(h:ℂ)*Function.Periodic.qParam h z) = 2*(Real.pi:ℂ)*I*f u := by
      rw [←hF,he]
      field_simp
      <;> ring
    rw [hcalc] at hB'
    have hh := (hA u).sub hB'
    rw [sub_self] at hh
    exact hh
  have hdiff : DifferentiableOn ℂ (fun w=>A w-B (Function.Periodic.qParam h w)) S :=
    fun z hz=>(hg z hz).differentiableAt.differentiableWithinAt
  have hder : S.EqOn (deriv (fun w=>A w-B (Function.Periodic.qParam h w))) 0 :=
    fun z hz=>(hg z hz).deriv
  have hI : Complex.I∈S := by show 0<Complex.I.im; simp
  let c:=A Complex.I-B (Function.Periodic.qParam h Complex.I)
  refine ⟨fun q=>B q+c,?_,fun z=>?_⟩
  · apply DifferentiableOn.analyticOnNhd ?_ isOpen_ball
    intro z hz
    exact ((hB z hz).add_const c).differentiableAt.differentiableWithinAt
  · have H := hSo.is_const_of_deriv_eq_zero hSc hdiff hder z.im_pos hI
    change A z-B (Function.Periodic.qParam h z)=c at H
    linear_combination H
#print axioms analytic_factor
#print axioms cusp_primitive
end
end BSDReal
