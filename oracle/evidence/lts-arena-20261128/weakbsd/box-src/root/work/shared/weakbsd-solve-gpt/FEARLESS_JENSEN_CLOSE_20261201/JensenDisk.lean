import LocalClosing
import Mathlib.Analysis.Complex.JensenFormula
/-! Normalize the genuine elliptic q series by its first power.
Jensen's inequality applies with a nonzero central value and an explicit
linear Hasse envelope, independently of modularity or BSD. -/
namespace FearlessJensen
open Complex Set Filter MeasureTheory
open scoped Topology BigOperators
set_option maxHeartbeats 10000000

noncomputable def A (E:WeierstrassCurve ℚ) (k:ℕ) : ℂ :=
  E.LFunction (k+1)

noncomputable def D (E:WeierstrassCurve ℚ) (z:ℂ) : ℂ :=
  ∑' k:ℕ,A E k*z^k

noncomputable def P (E:WeierstrassCurve ℚ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (A E)

theorem A_zero (E:WeierstrassCurve ℚ) : A E 0=1 := by
  unfold A
  norm_num [WeierstrassCurve.LFunction_isMultiplicative E |>.map_one]

theorem A_norm (E:WeierstrassCurve ℚ) (k:ℕ) :
    ‖A E k‖≤2*((k:ℝ)+1) := by
  rw [A,Complex.norm_intCast]
  simpa only [Nat.cast_add,Nat.cast_one] using
    FearlessLinearHasse.all_curves_linear_coefficient E (k+1)

theorem majorant_summable (r:ℝ) (hr:0≤r) (hr1:r<1) :
    Summable (fun k:ℕ=>2*((k:ℝ)+1)*r^k) := by
  have hn : ‖r‖<1 := by simpa [Real.norm_eq_abs,abs_of_nonneg hr] using hr1
  have h := summable_pow_mul_geometric_of_norm_lt_one 1 hn
  simp only [pow_one] at h
  have hg := summable_geometric_of_lt_one hr hr1
  exact ((h.add hg).mul_left 2).congr (by intro k; ring)

theorem majorant_sum (r:ℝ) (hr:0≤r) (hr1:r<1) :
    (∑' k:ℕ,2*((k:ℝ)+1)*r^k)=2/(1-r)^2 := by
  have hn : ‖r‖<1 := by simpa [Real.norm_eq_abs,abs_of_nonneg hr] using hr1
  have h := summable_pow_mul_geometric_of_norm_lt_one 1 hn
  simp only [pow_one] at h
  have hg := summable_geometric_of_lt_one hr hr1
  simp_rw [show ∀ k:ℕ,2*((k:ℝ)+1)*r^k=2*((k:ℝ)*r^k+r^k) by intro k;ring]
  rw [tsum_mul_left,h.tsum_add hg,FearlessGeometricMoments.geom1 r hr hr1,
    tsum_geometric_of_lt_one hr hr1]
  field_simp
  ring

theorem D_summable (E:WeierstrassCurve ℚ) (z:ℂ) (hz:‖z‖<1) :
    Summable (fun k:ℕ=>A E k*z^k) := by
  apply Summable.of_norm_bounded (majorant_summable ‖z‖ (norm_nonneg _) hz)
  intro k
  rw [norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_right (A_norm E k) (by positivity)

theorem D_radius (E:WeierstrassCurve ℚ) : 1≤(P E).radius := by
  refine le_of_forall_lt_imp_le_of_dense fun r hr=>?_
  lift r to NNReal using hr.ne_top
  apply FormalMultilinearSeries.le_radius_of_summable
  simp only [P,FormalMultilinearSeries.ofScalars_norm]
  have hr' : ‖((r:ℝ):ℂ)‖<1 := by simpa using hr
  have h := (D_summable E (r:ℝ) hr').norm
  simpa [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg r.coe_nonneg] using h

theorem D_eq_sum (E:WeierstrassCurve ℚ) : D E=(P E).sum := by
  funext z
  unfold D P FormalMultilinearSeries.sum
  simp only [FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul]

theorem D_analytic (E:WeierstrassCurve ℚ) (z:ℂ) (hz:‖z‖<1) :
    AnalyticAt ℂ (D E) z := by
  rw [D_eq_sum]
  have h := (P E).hasFPowerSeriesOnBall (lt_of_lt_of_le zero_lt_one (D_radius E))
  apply h.analyticOnNhd z
  have hm : z∈Metric.eball (0:ℂ) 1 := by
    rw [←ENNReal.coe_one,Metric.eball_coe,NNReal.coe_one,mem_ball_zero_iff]
    exact hz
  exact Metric.eball_subset_eball (D_radius E) hm

theorem D_zero (E:WeierstrassCurve ℚ) : D E 0=1 := by
  unfold D
  have hs : (fun k:ℕ=>A E k*(0:ℂ)^k)=fun k=>if k=0 then 1 else 0 := by
    funext k
    cases k <;> simp [A_zero]
  rw [hs,tsum_ite_eq]

theorem D_bound (E:WeierstrassCurve ℚ) (z:ℂ) (hz:‖z‖<1) :
    ‖D E z‖≤2/(1-‖z‖)^2 := by
  have hs := (D_summable E z hz).norm
  have hm := majorant_summable ‖z‖ (norm_nonneg _) hz
  calc
    _ ≤ ∑' k:ℕ,‖A E k*z^k‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' k:ℕ,2*((k:ℝ)+1)*‖z‖^k :=
      hs.tsum_le_tsum (fun k=>by rw [norm_mul,norm_pow]; exact mul_le_mul_of_nonneg_right (A_norm E k) (by positivity)) hm
    _ = _ := majorant_sum _ (norm_nonneg _) hz

theorem disk_factor (E:WeierstrassCurve ℚ) (z:ℂ) (hz:‖z‖<1) :
    FearlessUniversalFourier.disk E z=z*D E z := by
  unfold FearlessUniversalFourier.disk D
  rw [(FearlessUniversalFourier.summable_disk E z hz).tsum_eq_zero_add]
  simp [FearlessUniversalFourier.a]
  rw [←tsum_mul_left]
  apply tsum_congr
  intro k
  unfold A
  rw [pow_succ]
  ring

#print axioms A_zero
#print axioms D_analytic
#print axioms D_zero
#print axioms D_bound
#print axioms disk_factor
end FearlessJensen
