import FiniteCrossings
/-! The genuine elliptic heat function has only finitely many zeros on
the entire normalized half-line, unconditionally on modularity. -/
namespace FearlessSignVariation
open FearlessUniversalFricke FearlessUniversalMomentBound
open Complex MeasureTheory Set Filter
open scoped Topology
set_option maxHeartbeats 10000000

theorem disk_analytic (E:WeierstrassCurve ℚ) (z:ℂ) (hz:‖z‖<1) :
    AnalyticAt ℂ (FearlessUniversalFourier.disk E) z := by
  rw [FearlessUniversalFourier.disk_eq_sum]
  have h := (FearlessUniversalFourier.p E).hasFPowerSeriesOnBall
    (lt_of_lt_of_le zero_lt_one (FearlessUniversalFourier.radius_ge_one E))
  apply h.analyticOnNhd z
  have hm : z ∈ Metric.eball (0:ℂ) 1 := by
    rw [← ENNReal.coe_one,Metric.eball_coe,NNReal.coe_one,mem_ball_zero_iff]
    exact hz
  exact Metric.eball_subset_eball (FearlessUniversalFourier.radius_ge_one E) hm

theorem heat_real_analytic (E:WeierstrassCurve ℚ) (c:ℝ) (hc:0<c) (t:ℝ) (ht:0<t) :
    AnalyticAt ℝ (F E c) t := by
  have hq : ‖(Real.exp (-(c*t)):ℂ)‖<1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr (mul_pos hc ht))
  have hd : AnalyticAt ℝ (FearlessUniversalFourier.disk E) (Real.exp (-(c*t)):ℂ) :=
    (disk_analytic E _ hq).restrictScalars
  have hx : AnalyticAt ℝ (fun u:ℝ=>Real.exp (-(c*u))) t := by fun_prop
  have hcast : AnalyticAt ℝ (fun u:ℝ=>(Real.exp (-(c*u)):ℂ)) t :=
    (Complex.ofRealCLM.analyticAt _).comp hx
  have hcomp := AnalyticAt.comp (f:=fun u:ℝ=>(Real.exp (-(c*u)):ℂ)) hd hcast
  have hreal := AnalyticAt.comp (f:=FearlessUniversalFourier.disk E ∘ (fun u:ℝ=>(Real.exp (-(c*u)):ℂ))) (Complex.reCLM.analyticAt _) hcomp
  apply hreal.congr
  filter_upwards [eventually_gt_nhds ht] with u hu
  change (FearlessUniversalFourier.disk E (Real.exp (-(c*u)):ℂ)).re = F E c u
  rw [← heat_disk E c u hc hu]
  rfl

theorem not_identically_zero (E:WeierstrassCurve ℚ) (c:ℝ) (hc:0<c) :
    ¬ EqOn (F E c) 0 (Ioi 0) := by
  intro h
  let t := max 1 (64/c)
  have ht : 0<t := zero_lt_one.trans_le (le_max_left _ _)
  have hct : 64≤c*t := by
    have hh := (div_le_iff₀ hc).mp (le_max_right (1:ℝ) (64/c))
    simpa [t,mul_comm] using hh
  have hpos := (half_pos (Real.exp_pos (-(c*t)))).trans_le
    (FearlessExplicitUniversalBound.F_lower E c t hc ht hct)
  have hz := h (show t∈Ioi (0:ℝ) from ht)
  change F E c t=0 at hz
  linarith

theorem finite_zeros_half (E:WeierstrassCurve ℚ) (c:ℝ) (hc:0<c) :
    {t:ℝ | 1≤t ∧ F E c t=0}.Finite := by
  let T := max 1 (64/c)
  let Z := {t:ℝ | 1≤t ∧ F E c t=0}
  have hT : 1≤T := le_max_left _ _
  have hsubset : Z ⊆ Icc (1:ℝ) T := by
    intro t ht
    refine ⟨ht.1,?_⟩
    by_contra! h
    have ht0 : 0<t := zero_lt_one.trans_le ht.1
    have hct : 64≤c*t := by
      have hh := (div_le_iff₀ hc).mp ((le_max_right (1:ℝ) (64/c)).trans h.le)
      simpa [mul_comm] using hh
    have hpos := (half_pos (Real.exp_pos (-(c*t)))).trans_le
      (FearlessExplicitUniversalBound.F_lower E c t hc ht0 hct)
    exact (ne_of_gt hpos) ht.2
  have han : AnalyticOnNhd ℝ (F E c) (Ioi 0) :=
    fun t ht=>heat_real_analytic E c hc t ht
  have hne := (han.eqOn_zero_or_eventually_ne_zero_of_preconnected
    (convex_Ioi (0:ℝ)).isPreconnected).resolve_left (not_identically_zero E c hc)
  -- A compact subset of the positive half-line meets this discrete
  -- zero set in only finitely many points.
  have hsub : Icc (1:ℝ) T ⊆ Ioi 0 := fun t ht=>zero_lt_one.trans_le ht.1
  have hf := (isCompact_Icc (a:=(1:ℝ)) (b:=T)).finite_sdiff_of_mem_codiscreteWithin
    (Filter.codiscreteWithin_mono hsub hne)
  apply hf.subset
  intro t ht
  exact ⟨hsubset ht,by simpa using ht.2⟩

#print axioms disk_analytic
#print axioms heat_real_analytic
#print axioms finite_zeros_half
end FearlessSignVariation
