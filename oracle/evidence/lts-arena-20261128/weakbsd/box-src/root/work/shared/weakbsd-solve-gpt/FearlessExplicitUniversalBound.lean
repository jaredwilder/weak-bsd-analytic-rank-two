import FearlessUniversalMomentBound
/-! Curve-independent envelope for the real heat function. -/
namespace FearlessExplicitUniversalBound
open FearlessUniversalMomentBound FearlessUniversalFricke FearlessSeriesBracket
open MeasureTheory Set Real Filter
open scoped Topology
set_option maxHeartbeats 10000000

noncomputable def a (E:WeierstrassCurve ℚ) (k:ℕ) : ℝ := E.LFunction (k+1)

theorem a_bound (E:WeierstrassCurve ℚ) (k:ℕ) : |a E k|≤((k:ℝ)+1)^2 := by
  simpa only [a,Nat.cast_add,Nat.cast_one] using FearlessGlobal.elliptic_coefficient_bound E (k+1)

theorem a_zero (E:WeierstrassCurve ℚ) : a E 0=1 := by
  unfold a
  exact_mod_cast (WeierstrassCurve.LFunction_isMultiplicative E).map_one

theorem F_eq (E:WeierstrassCurve ℚ) (c t:ℝ) (hc:0<c) (ht:0<t) :
    F E c t = series (a E) c t := by
  have hs := (FearlessUniversalMellin.heat_hasSum E c t hc ht).summable
  unfold F
  change (FearlessUniversalMellin.heat E c t).re = _
  unfold FearlessUniversalMellin.heat series
  rw [Complex.re_tsum hs]
  apply tsum_congr
  intro k
  have heq : ((E.LFunction (k+1):ℂ) *
      (Real.exp (-(c * ((k:ℝ)+1) * t)):ℂ)).re =
      ((E.LFunction (k+1)):ℝ)*Real.exp (-(c * ((k:ℝ)+1) * t)) := by
    norm_cast
  rw [heq]
  unfold q a
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem F_abs_bound (E:WeierstrassCurve ℚ) (c t:ℝ) (hc:0<c) (ht:1≤t) :
    |F E c t|≤2/(1-Real.exp (-c))^3 := by
  have ht0 : 0<t := by linarith
  let r := q c t
  let u := Real.exp (-c)
  have hr : 0<r := Real.exp_pos _
  have hu : 0<u := Real.exp_pos _
  have hu1 : u<1 := by unfold u; rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have hru : r≤u := Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hc.le (sub_nonneg.mpr ht)])
  have hr1 := hru.trans_lt hu1
  rw [F_eq E c t hc ht0]
  have h := series_tail (a E) (a_bound E) hr.le hr1 0
  simp only [Finset.range_zero,Finset.sum_empty,sub_zero] at h
  change _ ≤ tail r 1 at h
  apply h.trans
  unfold tail
  norm_num
  have hden : 0<1-r := by linarith
  have he : r*((1-r)⁻¹+2*r/(1-r)^2+r*(1+r)/(1-r)^3)=r*(1+r)/(1-r)^3 := by
    field_simp
    ring
  rw [he]
  apply div_le_div₀
  · positivity
  · nlinarith [mul_nonneg hr.le (show 0≤1-r by linarith)]
  · exact pow_pos (sub_pos.mpr hu1) 3
  · exact pow_le_pow_left₀ (by linarith) (by linarith) _

theorem q_small (c t:ℝ) (hct:64≤c*t) : q c t ≤ 1/1000 := by
  have h := Real.add_one_le_exp (c*t/2)
  have hp : (0:ℝ)≤1+c*t/2 := by linarith
  have hs := pow_le_pow_left₀ hp (by simpa [add_comm] using h) 2
  have he : Real.exp (c*t/2)^2=Real.exp (c*t) := by
    rw [pow_two,←Real.exp_add]
    congr 1
    ring
  rw [he] at hs
  have h1000 : (1000:ℝ)≤Real.exp (c*t) := by nlinarith
  unfold q
  rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  norm_num
  exact h1000

theorem F_lower (E:WeierstrassCurve ℚ) (c t:ℝ) (hc:0<c) (ht:0<t)
    (hct:64≤c*t) : Real.exp (-(c*t))/2 ≤ F E c t := by
  let r := q c t
  have hr : 0<r := Real.exp_pos _
  have hs : r≤1/1000 := q_small c t hct
  have hr1 : r<1 := hs.trans_lt (by norm_num)
  rw [F_eq E c t hc ht]
  have h := series_tail (a E) (a_bound E) hr.le hr1 1
  simp only [Finset.sum_range_one,a_zero,zero_add,pow_one,one_mul] at h
  have hb : tail r 2 ≤ 10*r^2 := by
    have hd : 0<1-r := by linarith
    have hbase : (9/10:ℝ)≤1-r := by linarith
    have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤9/10) hbase 2
    have h3 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤9/10) hbase 3
    have h1 : 4/(1-r)≤8 := (div_le_iff₀ hd).mpr (by linarith)
    have h4 : 4*r/(1-r)^2≤1 := (div_le_iff₀ (pow_pos hd 2)).mpr (by nlinarith)
    have h5 : r*(1+r)/(1-r)^3≤1 := (div_le_iff₀ (pow_pos hd 3)).mpr (by nlinarith [mul_nonneg hr.le (show 0≤1-r by linarith)])
    unfold tail
    norm_num
    have h6 : 4/(1-r)+4*r/(1-r)^2+r*(1+r)/(1-r)^3≤10 := by linarith
    simpa [mul_comm] using mul_le_mul_of_nonneg_left h6 (sq_nonneg r)
  have hb2 : tail r 2≤r/2 := hb.trans (by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hs)])
  have hl := (abs_le.mp h).1
  change r/2 ≤ series (a E) c t
  change -(tail r 2) ≤ series (a E) c t-r at hl
  linarith

#print axioms F_eq
#print axioms F_abs_bound
#print axioms F_lower
end FearlessExplicitUniversalBound
