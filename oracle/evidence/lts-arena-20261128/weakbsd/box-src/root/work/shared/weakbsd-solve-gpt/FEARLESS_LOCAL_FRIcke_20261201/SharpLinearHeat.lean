import LinearTailAllCurves
/-! Genuine universal sharp positivity from the linear Hasse envelope. -/
namespace FearlessLinearHasse
open FearlessUniversalMomentBound FearlessExplicitUniversalBound FearlessSeriesBracket
open Real Set
set_option maxHeartbeats 10000000

theorem exp_neg_quarter_upper : Real.exp (-(1/4:ℝ))≤4/5 := by
  rw [Real.exp_neg]
  rw [←one_div]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  linarith [Real.add_one_le_exp (1/4:ℝ)]

theorem q_small_seven_quarters (x:ℝ) (hx:7/4≤x) :
    Real.exp (-x)≤11/60 := by
  have hh : Real.exp (-(7/4:ℝ)) =
      (Real.exp (-(1/2:ℝ)))^3*Real.exp (-(1/4:ℝ)) := by
    rw [←Real.exp_nat_mul,←Real.exp_add]
    norm_num
  have hb := GPT6SharpHeat.exp_neg_half_le_sixtyone_hundred
  calc
    _ ≤ Real.exp (-(7/4:ℝ)) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := hh
    _ ≤ (61/100:ℝ)^3*(4/5) :=
      mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le hb 3)
        exp_neg_quarter_upper (Real.exp_pos _).le (by norm_num)
    _ ≤ _ := by norm_num

theorem linear_tail_lt_q (r:ℝ) (hr:0<r) (hq:r≤11/60) :
    tail2 r 2<r := by
  have hd : 0<1-r := by linarith
  have h2 : (0:ℝ)<(1-r)^2 := sq_pos_of_pos hd
  unfold tail2
  norm_num only [Nat.cast_ofNat]
  have hh : 1-6*r+3*r^2>0 := by
    have hh := mul_nonneg (sub_nonneg.mpr hq)
      (show 0≤6-3*(11/60+r) by linarith)
    nlinarith
  rw [show 2*r^2*(2/(1-r)+r/(1-r)^2) =
    (2*r^2*(2*(1-r)+r))/(1-r)^2 by field_simp]
  apply (div_lt_iff₀ h2).mpr
  nlinarith [mul_pos hr hh]

theorem heat_positive_ct_seven_quarters (E:WeierstrassCurve ℚ) (c t:ℝ)
    (hc:0<c) (ht:0<t) (hct:7/4≤c*t) : 0<F E c t := by
  let r := q c t
  have hr : 0<r := Real.exp_pos _
  have hq : r≤11/60 := q_small_seven_quarters (c*t) hct
  have htbound := true_linear_fourier_tail E c t hc ht 1
  simp only [Finset.sum_range_one,a_zero,zero_add,pow_one,one_mul] at htbound
  have htail := linear_tail_lt_q r hr hq
  have hh := (abs_le.mp htbound).1
  change -tail2 r 2 ≤ F E c t-r at hh
  linarith

#print axioms exp_neg_quarter_upper
#print axioms q_small_seven_quarters
#print axioms linear_tail_lt_q
#print axioms heat_positive_ct_seven_quarters
end FearlessLinearHasse
