import GenericHeatPositive
import E2605FarMomentNonnegative
import Audited2605Scale
/-!
Sharpen previous 64 threshold by a factor >21: for all rational
elliptic curves, positivity of the real heat series already follows
from c*t >= 3, using a factor-three exponential lower bound
  exp(x) >= (1+x/3)^3 >= 8
and an exact quadratic-geometric tail domination for q<=1/8.
All genuine infinite coefficients are controlled, no finite truncation.
-/
namespace GPT6ShortGrid
open FearlessSeriesBracket GPT6SignedBridge

theorem sharper_quadratic_tail_lt_q (r:ℝ) (hr:0<r)
    (hrSmall:r≤(1/8:ℝ)) : FearlessSeriesBracket.tail r 2 < r := by
  have hn : (0:ℝ)≤r := hr.le
  have hd : 0<1-r := by linarith
  have hbase : (7/8:ℝ)≤1-r := by linarith
  have hs2 : (1/2:ℝ) ≤ (1-r)^2 := by
    have hh := pow_le_pow_left₀ (by norm_num:(0:ℝ)≤7/8) hbase 2
    nlinarith
  have hs3 : (1/2:ℝ) ≤ (1-r)^3 := by
    have hh := pow_le_pow_left₀ (by norm_num:(0:ℝ)≤7/8) hbase 3
    nlinarith
  have hb1 : 4/(1-r) ≤ (5:ℝ) := by
    apply (div_le_iff₀ hd).mpr
    nlinarith
  have hb2 : 4*r/(1-r)^2 ≤ (1:ℝ) := by
    apply (div_le_iff₀ (pow_pos hd 2)).mpr
    nlinarith
  have hb3 : r*(1+r)/(1-r)^3 ≤ (1:ℝ) := by
    apply (div_le_iff₀ (pow_pos hd 3)).mpr
    nlinarith
  have hbr : 4/(1-r)+4*r/(1-r)^2+r*(1+r)/(1-r)^3 ≤ (7:ℝ) := by
    linarith
  have hbound : FearlessSeriesBracket.tail r 2 ≤ 7*r^2 := by
    unfold FearlessSeriesBracket.tail
    norm_num
    simpa only [mul_comm] using
      mul_le_mul_of_nonneg_left hbr (sq_nonneg r)
  have hstr : 7*r^2<r := by
    nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hrSmall)]
  exact hbound.trans_lt hstr

theorem exp_neg_le_eighth_of_three (x:ℝ) (hx:3≤x) :
    Real.exp (-x) ≤ (1/8:ℝ) := by
  have he : 1+x/3 ≤ Real.exp (x/3) := by
    simpa only [add_comm] using Real.add_one_le_exp (x/3)
  have hbase : (2:ℝ) ≤ 1+x/3 := by linarith
  have hp1 : (2:ℝ)^3 ≤ (1+x/3)^3 :=
    pow_le_pow_left₀ (by norm_num) hbase 3
  have hp2 : (1+x/3)^3 ≤ Real.exp (x/3)^3 :=
    pow_le_pow_left₀ (by linarith) he 3
  have heq : Real.exp (x/3)^3 = Real.exp x := by
    rw [pow_succ,pow_two, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hge : (8:ℝ) ≤ Real.exp x := by
    rw [heq] at hp2
    norm_num at hp1
    linarith
  have hp : (0:ℝ)<Real.exp x := Real.exp_pos x
  have hi : 1/Real.exp x ≤ (1/8:ℝ) := by
    apply (div_le_iff₀ hp).mpr
    nlinarith
  rw [Real.exp_neg]
  simpa only [one_div] using hi

theorem real_heat_positive_of_three
    (a:ℕ→ℝ) (ha:∀ k, |a k|≤((k:ℝ)+1)^2) (ha0:a 0=1)
    (c t:ℝ) (hct:3≤c*t) :
    0 < FearlessSeriesBracket.series a c t := by
  let r : ℝ := FearlessSeriesBracket.q c t
  have hr : 0<r := Real.exp_pos _
  have hrSmall : r≤(1/8:ℝ) := by
    unfold r FearlessSeriesBracket.q
    exact exp_neg_le_eighth_of_three (c*t) hct
  have hr1 : r<1 := lt_of_le_of_lt hrSmall (by norm_num)
  have htailbound := sharper_quadratic_tail_lt_q r hr hrSmall
  have htail := FearlessSeriesBracket.series_tail a ha hr.le hr1 1
  have hfirst : (∑ k ∈ Finset.range 1, a k*r^(k+1)) = r := by
    simp [ha0]
  rw [hfirst] at htail
  have hle : -(FearlessSeriesBracket.tail r 2) ≤
      FearlessSeriesBracket.series a c t-r := by
    simpa only [FearlessSeriesBracket.series,r] using (abs_le.mp htail).1
  linarith

#print axioms sharper_quadratic_tail_lt_q
#print axioms exp_neg_le_eighth_of_three
#print axioms real_heat_positive_of_three
end GPT6ShortGrid
