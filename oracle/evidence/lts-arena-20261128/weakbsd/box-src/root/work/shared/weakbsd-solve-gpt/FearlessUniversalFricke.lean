import FearlessCuspAuto
/-! Genuine universal heat-pair from a single self-dual Fricke identity.
Neither full modularity nor separate cusp laws are needed on this route. -/
namespace FearlessUniversalFricke
open Complex UpperHalfPlane Filter Set MeasureTheory Asymptotics
open scoped Topology Manifold ModularForm CongruenceSubgroup
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
noncomputable abbrev heat := FearlessUniversalMellin.heat

theorem heat_disk (E : WeierstrassCurve ℚ) (c t:ℝ) (hc:0<c) (ht:0<t) :
    heat E c t = FearlessUniversalFourier.disk E (Real.exp (-(c*t)):ℂ) := by
  have hq : ‖(Real.exp (-(c*t)):ℂ)‖ < 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr (mul_pos hc ht))
  have hs := FearlessUniversalFourier.summable_disk E _ hq
  unfold FearlessUniversalFourier.disk
  rw [hs.tsum_eq_zero_add]
  simp only [FearlessUniversalFourier.a,pow_zero,mul_one]
  have hz : (E.LFunction 0:ℂ)=0 := by simp
  rw [hz,zero_add]
  apply tsum_congr
  intro k
  congr 1
  rw [← Complex.ofReal_pow,← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

theorem heat_cont (E : WeierstrassCurve ℚ) (c:ℝ) (hc:0<c) :
    ContinuousOn (heat E c) (Ioi 0) := by
  intro t ht
  have ht0 : 0<t := ht
  have hq : ‖(Real.exp (-(c*t)):ℂ)‖ < 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr (mul_pos hc ht0))
  have hqcont : ContinuousAt (fun u:ℝ => (Real.exp (-(c*u)):ℂ)) t := by fun_prop
  have h : ContinuousAt (fun u:ℝ => FearlessUniversalFourier.disk E (Real.exp (-(c*u)):ℂ)) t :=
    ContinuousAt.comp (g:=FearlessUniversalFourier.disk E) (f:=fun u:ℝ => (Real.exp (-(c*u)):ℂ)) (FearlessUniversalFourier.disk_diff E hq).continuousAt hqcont
  exact h.continuousWithinAt.congr (fun u hu => heat_disk E c u hc hu) (heat_disk E c t hc ht0)

theorem heat_top (E:WeierstrassCurve ℚ) (c:ℝ) (hc:0<c) (r:ℝ) :
    heat E c =O[atTop] (fun t:ℝ => t^r) := by
  have hd := (FearlessUniversalFourier.disk_diff E (z:=0) (by simp)).isBigO_sub
  rw [FearlessUniversalFourier.disk_zero E] at hd
  simp only [sub_zero] at hd
  have ht : Tendsto (fun t:ℝ => (Real.exp (-(c*t)):ℂ)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (show -c<0 by linarith))
    have h' := Complex.continuous_ofReal.continuousAt.tendsto.comp h
    simpa [Function.comp_def,neg_mul] using h'
  have hb := hd.comp_tendsto ht
  have he : heat E c =ᶠ[atTop] fun t:ℝ => FearlessUniversalFourier.disk E (Real.exp (-(c*t)):ℂ) := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact heat_disk E c t hc ht
  have ho : (fun t:ℝ => (Real.exp (-(c*t)):ℂ)) =O[atTop] (fun t:ℝ => t^r) := by
    rw [← isBigO_norm_left]
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),neg_mul] using
      (isLittleO_exp_neg_mul_rpow_atTop hc r).isBigO
  exact he.isBigO.trans (hb.trans ho)

def FrickeLaw (E:WeierstrassCurve ℚ) (c:ℝ) (ε:ℂ) : Prop :=
  ∀ t:ℝ, 0<t → heat E c (1/t) = ε * (t:ℂ)^2 * heat E c t

noncomputable def pair (E:WeierstrassCurve ℚ) (c:ℝ) (hc:0<c) (ε:ℂ) (he:ε≠0)
    (h:FrickeLaw E c ε) : WeakFEPair ℂ where
  f := heat E c
  g := heat E c
  k := 2
  ε := ε
  f₀ := 0
  g₀ := 0
  hf_int := (heat_cont E c hc).locallyIntegrableOn measurableSet_Ioi
  hg_int := (heat_cont E c hc).locallyIntegrableOn measurableSet_Ioi
  hk := by norm_num
  hε := he
  h_feq t ht := by
    simpa [one_div,smul_eq_mul] using h t ht
  hf_top r := by simpa using heat_top E c hc r
  hg_top r := by simpa using heat_top E c hc r

theorem match_pair (E:WeierstrassCurve ℚ) (c:ℝ) (hc:0<c) (ε:ℂ) (he:ε≠0)
    (h:FrickeLaw E c ε) (s:ℂ) (hs:3/2<s.re) :
    (pair E c hc ε he h).Λ s*Gnorm (Complex.log (c:ℂ)) s=E.toAffine.LSeries s := by
  rw [WeakFEPair.Λ_eq_mellin_of_zero' _ rfl rfl]
  exact FearlessUniversalMellin.heat_match E c hc s hs

#print axioms heat_disk
#print axioms heat_cont
#print axioms heat_top
#print axioms pair
#print axioms match_pair
end FearlessUniversalFricke
