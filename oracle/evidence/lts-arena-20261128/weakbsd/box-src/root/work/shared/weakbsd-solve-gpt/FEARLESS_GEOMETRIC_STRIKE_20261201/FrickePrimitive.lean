import CMTraceMap
/-! Genuine complex Fricke invariance of the actual Fourier primitive,
from the already established real heat law with sign -1. -/
namespace FearlessGeometry
open Complex Set Filter FearlessUniversalFricke
open scoped Topology
set_option maxHeartbeats 10000000

noncomputable def U : Set ℂ := {z|0<z.im}
theorem U_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
theorem U_connected : IsPreconnected U := (convex_halfSpace_gt Complex.imLm.isLinear 0).isPreconnected

noncomputable def f (E:WeierstrassCurve ℚ) (z:ℂ) : ℂ :=
  FearlessUniversalFourier.disk E (Function.Periodic.qParam 1 z)

noncomputable def w (s:ℝ) (z:ℂ) : ℂ := -(s:ℂ)^2/z

theorem w_mem (s:ℝ) (hs:0<s) (z:ℂ) (hz:z∈U) : w s z∈U := by
  have hz0 : z≠0 := by intro h; rw [h] at hz; exact (lt_irrefl (0:ℝ)) hz
  change 0<(w s z).im
  unfold w
  rw [Complex.div_im]
  simp [pow_two,Complex.mul_re,Complex.mul_im]
  have hnorm := Complex.normSq_pos.mpr hz0
  change 0<z.im at hz
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) hnorm

theorem f_analytic (E:WeierstrassCurve ℚ) : AnalyticOnNhd ℂ (f E) U := by
  intro z hz
  have hq := Function.Periodic.norm_qParam_lt_one (h:=1) (by norm_num) hz
  rw [show f E=FearlessUniversalFourier.disk E ∘ Function.Periodic.qParam 1 from rfl]
  have hd : AnalyticAt ℂ (FearlessUniversalFourier.disk E) (Function.Periodic.qParam 1 z) := by
    have hh : AnalyticAt ℂ (fun q:ℂ=>q*FearlessJensen.D E q) (Function.Periodic.qParam 1 z) := analyticAt_id.mul (FearlessJensen.D_analytic E _ hq)
    apply hh.congr
    filter_upwards [((isOpen_lt continuous_norm continuous_const).mem_nhds hq : {q:ℂ|‖q‖<1}∈𝓝 (Function.Periodic.qParam 1 z))] with q hq
    exact (FearlessJensen.disk_factor E q hq).symm
  exact hd.comp (by unfold Function.Periodic.qParam; fun_prop)

theorem w_deriv (s:ℝ) (z:ℂ) (hz:z∈U) :
    HasDerivAt (w s) ((s:ℂ)^2/z^2) z := by
  have hz0 : z≠0 := by intro h; rw [h] at hz; exact (lt_irrefl (0:ℝ)) hz
  have hh := (hasDerivAt_const z (-(s:ℂ)^2)).fun_div (hasDerivAt_id z) hz0
  change HasDerivAt (fun z:ℂ=> -(s:ℂ)^2/z) _ z
  simpa [id_eq] using hh

theorem w_axis (s t:ℝ) (hs:0<s) (ht:0<t) :
    w s ((s*t:ℝ)*I)=((s/t:ℝ)*I) := by
  have hs0 : (s:ℂ)≠0 := ofReal_ne_zero.mpr hs.ne'
  have ht0 : (t:ℂ)≠0 := ofReal_ne_zero.mpr ht.ne'
  unfold w
  push_cast
  field_simp [hs0,ht0,I_ne_zero]
  rw [I_sq]

theorem axis_f (E:WeierstrassCurve ℚ) (s t:ℝ) (hs:0<s) (ht:0<t) :
    f E ((s*t:ℝ)*I)=heat E (2*Real.pi*s) t := by
  rw [heat_disk E _ _ (by positivity) ht]
  unfold f Function.Periodic.qParam
  congr 1
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  linear_combination 2*(Real.pi:ℂ)*(s:ℂ)*(t:ℂ)*I_sq

theorem complex_fricke (E:WeierstrassCurve ℚ) (s:ℝ) (hs:0<s)
    (h:FrickeLaw E (2*Real.pi*s) (-1)) (z:ℂ) (hz:z∈U) :
    ((s:ℂ)^2/z^2)*f E (w s z)=f E z := by
  let F : ℂ→ℂ := fun z=>((s:ℂ)^2/z^2)*f E (w s z)
  have hF : AnalyticOnNhd ℂ F U := by
    intro z hz
    have hz0 : z≠0 := by intro h; rw [h] at hz; exact (lt_irrefl (0:ℝ)) hz
    have ha : AnalyticAt ℂ (w s) z := by unfold w; fun_prop
    have hf := (f_analytic E (w s z) (w_mem s hs z hz)).comp ha
    have hz2 : z^2≠0 := pow_ne_zero _ hz0
    exact (by fun_prop : AnalyticAt ℂ (fun z:ℂ=>(s:ℂ)^2/z^2) z).mul hf
  have haxis (t:ℝ) (ht:0<t) : F ((s*t:ℝ)*I)=f E ((s*t:ℝ)*I) := by
    have hs0 : (s:ℂ)≠0 := ofReal_ne_zero.mpr hs.ne'
    have ht0 : (t:ℂ)≠0 := ofReal_ne_zero.mpr ht.ne'
    unfold F
    rw [w_axis s t hs ht,←show s*(1/t)=s/t by ring,
      axis_f E s (1/t) hs (by positivity),axis_f E s t hs ht,h t ht]
    push_cast
    field_simp [hs0,ht0,I_ne_zero]
    rw [I_sq]
    ring
  have hfixed : ((s:ℂ)*I)∈U := by change 0<((s:ℂ)*I).im; simpa [Complex.mul_im] using hs
  have hcl : (s:ℂ)*I∈closure ({z|F z=f E z}\{(s:ℂ)*I}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let t := 1+ε/(2*s)
    have ht : 0<t := by dsimp [t]; positivity
    refine ⟨((s*t:ℝ)*I),⟨haxis t ht,?_⟩,?_⟩
    · intro he
      have hh := congrArg Complex.im he
      simp [Complex.mul_im] at hh
      dsimp [t] at hh
      have heq : s*(1+ε/(2*s))=s+ε/2 := by field_simp <;> ring
      rw [heq] at hh
      linarith
    · rw [dist_eq_norm]
      have he : (s:ℂ)*I-((s*t:ℝ):ℂ)*I=(-(ε/2:ℝ):ℂ)*I := by
        dsimp [t]
        push_cast
        field_simp [ofReal_ne_zero.mpr hs.ne']
        <;> ring
      rw [he,norm_mul,Complex.norm_I,mul_one,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
      linarith
  exact (hF.eqOn_of_preconnected_of_mem_closure (f_analytic E) U_connected hfixed hcl) hz

theorem primitive_fricke (E:WeierstrassCurve ℚ) (s:ℝ) (hs:0<s)
    (h:FrickeLaw E (2*Real.pi*s) (-1)) (z:ℂ) (hz:z∈U) :
    qlog E (w s z)=qlog E z := by
  have hdiff (z:ℂ) (hz:z∈U) := qlog_deriv E z hz
  have hcomp (z:ℂ) (hz:z∈U) :=
    (hdiff (w s z) (w_mem s hs z hz)).comp z (w_deriv s z hz)
  have hfixed : ((s:ℂ)*I)∈U := by change 0<((s:ℂ)*I).im; simpa [Complex.mul_im] using hs
  have hwfixed : w s ((s:ℂ)*I)=(s:ℂ)*I := by
    simpa using w_axis s 1 hs (by norm_num)
  apply U_open.eqOn_of_deriv_eq U_connected
    (fun z hz=>(hcomp z hz).differentiableAt.differentiableWithinAt)
    (fun z hz=>(hdiff z hz).differentiableAt.differentiableWithinAt) _ hfixed _ hz
  · intro z hz
    rw [(hcomp z hz).deriv,(hdiff z hz).deriv]
    have hh := complex_fricke E s hs h z hz
    change ((2*Real.pi*I)*f E (w s z))*((s:ℂ)^2/z^2)=2*Real.pi*I*f E z
    calc
      _ = (2*Real.pi*I)*(((s:ℂ)^2/z^2)*f E (w s z)) := by ring
      _ = _ := by rw [hh]
  · change qlog E (w s ((s:ℂ)*I))=qlog E ((s:ℂ)*I)
    rw [hwfixed]

#print axioms complex_fricke
#print axioms primitive_fricke
end FearlessGeometry
