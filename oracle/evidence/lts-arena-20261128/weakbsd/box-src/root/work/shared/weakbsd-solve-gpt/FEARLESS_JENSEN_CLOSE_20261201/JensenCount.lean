import JensenDisk
/-! An explicit upper bound on the number of actual elliptic half-heat
zeros; uses Jensen's inequality, not any rank-sized crossing assumption. -/
namespace FearlessJensen
open Complex Set Filter MeasureTheory Metric
open FearlessUniversalMomentBound FearlessSignVariation
open scoped Topology BigOperators
set_option maxHeartbeats 10000000

theorem D_analytic_closedBall (E:WeierstrassCurve ℚ) (R:ℝ) (hR:0≤R) (hR1:R<1) :
    AnalyticOnNhd ℂ (D E) (closedBall 0 R) := by
  intro z hz
  apply D_analytic
  rw [mem_closedBall,dist_zero_right] at hz
  exact hz.trans_lt hR1

theorem D_order_finite (E:WeierstrassCurve ℚ) (z:ℂ) (hz:‖z‖<1) :
    analyticOrderAt (D E) z≠⊤ := by
  intro h
  have ha : AnalyticOnNhd ℂ (D E) (ball 0 1) :=
    fun w hw=>D_analytic E w (by simpa [mem_ball,dist_zero_right] using hw)
  have h0 : AnalyticOnNhd ℂ (0:ℂ→ℂ) (ball 0 1) := fun _ _=>analyticAt_const
  have hz' : z∈ball (0:ℂ) 1 := by simpa [mem_ball,dist_zero_right] using hz
  have he : D E =ᶠ[𝓝 z] 0 := analyticOrderAt_eq_top.mp h
  have heq := ha.eqOn_of_preconnected_of_eventuallyEq h0
    (convex_ball (0:ℂ) 1).isPreconnected hz' he
  have hh := heq (show (0:ℂ)∈ball 0 1 by simp)
  simp [D_zero] at hh

theorem divisor_ge_one (E:WeierstrassCurve ℚ) (r:ℝ) (hr:0<r) (hr1:r<1)
    (z:ℂ) (hz:z∈closedBall 0 r) (hzero:D E z=0) :
    1≤MeromorphicOn.divisor (D E) (closedBall 0 r) z := by
  have hn : ‖z‖<1 := (by simpa [mem_closedBall,dist_zero_right] using hz : ‖z‖≤r).trans_lt hr1
  have ha := D_analytic_closedBall E r hr.le hr1
  obtain ⟨k,hk⟩ := WithTop.ne_top_iff_exists.mp (D_order_finite E z hn)
  have hk0 : k≠0 := by
    intro h
    subst k
    have hh := (D_analytic E z hn).analyticOrderAt_eq_zero.mp hk.symm
    exact hh hzero
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply ha hz,←hk]
  change 1≤(k:ℤ)
  omega

theorem D_jensen (E:WeierstrassCurve ℚ) (r R:ℝ) (hr:0<r) (hrR:r<R) (hR:R<1) :
    (((∑ᶠ z:ℂ, MeromorphicOn.divisor (D E) (closedBall 0 r) z):ℤ):ℝ) ≤
      Real.log (2/(1-R)^2)/Real.log (R/r) := by
  have hR0 := hr.trans hrR
  have hM : 1≤(2:ℝ)/(1-R)^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hR))).mpr
    nlinarith [mul_nonneg hR0.le (sub_nonneg.mpr hR.le)]
  have ha := D_analytic_closedBall E R hR0.le hR
  have ha' : AnalyticOnNhd ℂ (D E) (closedBall 0 |R|) := by simpa [abs_of_pos hR0] using ha
  have hh := AnalyticOnNhd.sum_divisor_le (r:=r) (R:=R) (M:=2/(1-R)^2)
    (by simpa [abs_of_pos hr]) (by simpa [abs_of_pos hr,abs_of_pos hR0] using hrR)
    hM ha' (by simp [D_zero]) (by
      intro z hz
      have hz' : ‖z‖=R := by simpa [mem_sphere,dist_zero_right,abs_of_pos hR0] using hz
      simpa [hz'] using D_bound E z (hz'.trans_lt hR))
  rw [abs_of_pos hr] at hh
  exact (by simpa only [D_zero,norm_one,div_one] using hh)

theorem count_finite_zeros (E:WeierstrassCurve ℚ) (r:ℝ) (hr:0<r) (hr1:r<1)
    (S:Finset ℂ) (hS:∀ z∈S,z∈closedBall 0 r ∧ D E z=0) :
    (S.card:ℤ)≤∑ᶠ z:ℂ, MeromorphicOn.divisor (D E) (closedBall 0 r) z := by
  classical
  let d := MeromorphicOn.divisor (D E) (closedBall 0 r)
  have hd : ∀ z,0≤d z := fun z=>MeromorphicOn.AnalyticOnNhd.divisor_nonneg (D_analytic_closedBall E r hr.le hr1) z
  have hf := d.finiteSupport (isCompact_closedBall (0:ℂ) r)
  have hs : S⊆hf.toFinset := by
    intro z hz
    rw [Set.Finite.mem_toFinset]
    change d z≠0
    have hh := divisor_ge_one E r hr hr1 z (hS z hz).1 (hS z hz).2
    change 1≤d z at hh
    omega
  calc
    _ = ∑ z∈S,(1:ℤ) := by simp
    _ ≤ ∑ z∈S,d z := Finset.sum_le_sum (fun z hz=>divisor_ge_one E r hr hr1 z (hS z hz).1 (hS z hz).2)
    _ ≤ ∑ z∈hf.toFinset,d z := Finset.sum_le_sum_of_subset_of_nonneg hs (fun z _ _=>hd z)
    _ = _ := by
      symm
      change ∑ᶠ z:ℂ,d z = _
      apply finsum_eq_sum_of_support_subset
      intro z hz
      simpa using hz

theorem heat_zero_maps (E:WeierstrassCurve ℚ) (c t:ℝ) (hc:0<c)
    (ht:1<t) (hz:F E c t=0) :
    ((Real.exp (-(c*t)):ℂ)∈closedBall 0 (Real.exp (-c))) ∧
      D E (Real.exp (-(c*t)):ℂ)=0 := by
  have hq : ‖(Real.exp (-(c*t)):ℂ)‖=Real.exp (-(c*t)) := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  have he : Real.exp (-(c*t))≤Real.exp (-c) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_pos hc (sub_pos.mpr ht)]
  have hr : Real.exp (-c)<1 := by rw [←Real.exp_zero]; exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr hc)
  have hq1 : ‖(Real.exp (-(c*t)):ℂ)‖<1 := by rw [hq]; exact he.trans_lt hr
  refine ⟨?_,?_⟩
  · rw [mem_closedBall,dist_zero_right,hq]; exact he
  have h0 := FearlessLocalFricke.real_heat_cast E c t
  rw [hz,Complex.ofReal_zero] at h0
  have hh := FearlessUniversalFricke.heat_disk E c t hc (by linarith)
  rw [←h0,disk_factor E _ hq1] at hh
  have hne : (Real.exp (-(c*t)):ℂ)≠0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  exact (mul_eq_zero.mp hh.symm).resolve_left hne

theorem zero_count_jensen (E:WeierstrassCurve ℚ) (c R:ℝ) (hc:0<c)
    (hR:Real.exp (-c)<R) (hR1:R<1) :
    (zeroCount E c:ℝ)≤ Real.log (2/(1-R)^2)/Real.log (R/Real.exp (-c)) := by
  classical
  have hf : {t:ℝ | 1<t ∧ F E c t=0}.Finite :=
    (finite_zeros_half E c hc).subset (fun t ht=>⟨ht.1.le,ht.2⟩)
  let Z := hf.toFinset
  let f : ℝ→ℂ := fun t=>(Real.exp (-(c*t)):ℂ)
  have hinj : Function.Injective f := by
    intro x y he
    have hh := Real.exp_injective (Complex.ofReal_injective he)
    nlinarith [mul_left_cancel₀ hc.ne' (show c*x=c*y by linarith)]
  let S := Z.image f
  have hS (z:ℂ) (hz:z∈S) :
      z∈closedBall 0 (Real.exp (-c)) ∧ D E z=0 := by
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
    have hh := hf.mem_toFinset.mp ht
    exact heat_zero_maps E c t hc hh.1 hh.2
  have hcard : S.card=zeroCount E c := by
    unfold S
    rw [Finset.card_image_of_injective Z hinj]
    change hf.toFinset.card=Nat.card (↑{t:ℝ | 1<t ∧ F E c t=0}:Type)
    letI := hf.fintype
    rw [hf.card_toFinset,Nat.card_eq_fintype_card]
  have h := count_finite_zeros E (Real.exp (-c)) (Real.exp_pos _) (hR.trans hR1) S hS
  have hj := D_jensen E (Real.exp (-c)) R (Real.exp_pos _) hR hR1
  rw [hcard] at h
  have hh : (zeroCount E c:ℝ)≤(((∑ᶠ z:ℂ, MeromorphicOn.divisor (D E) (closedBall 0 (Real.exp (-c))) z):ℤ):ℝ) := by exact_mod_cast h
  exact hh.trans hj

#print axioms D_order_finite
#print axioms divisor_ge_one
#print axioms D_jensen
#print axioms count_finite_zeros
#print axioms heat_zero_maps
#print axioms zero_count_jensen
end FearlessJensen
