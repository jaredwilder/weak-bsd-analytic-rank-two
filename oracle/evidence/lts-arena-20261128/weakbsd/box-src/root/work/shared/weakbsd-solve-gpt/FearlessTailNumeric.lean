import FearlessTail3
namespace FearlessTailNumeric
open FearlessExplicit2605 FearlessExplicitClose FearlessSeriesBracket FearlessTail3 MeasureTheory Set Real
set_option maxHeartbeats 10000000

theorem exp_neg_one_upper : Real.exp (-1) ≤ 3/8 := by
  have h := Real.exp_one_gt_d9
  rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

theorem exp_neg_42_upper : Real.exp (-42) ≤ (3/8:ℝ)^42 := by
  rw [show (-42:ℝ) = (42:ℕ)*(-1:ℝ) by norm_num,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_one_upper _

theorem q_upper (t:ℝ) (ht:1≤t) : q C t ≤ (999574/1000000:ℝ) := by
  have hcl := FearlessMomentGrid.scale_interval.1
  have hCt : (4263803/10000000000:ℝ) ≤ C*t := by nlinarith [mul_nonneg Cpos.le (sub_nonneg.mpr ht)]
  calc
    q C t ≤ Real.exp (-(4263803/10000000000:ℝ)) := Real.exp_le_exp.mpr (neg_le_neg hCt)
    _ = (Real.exp (4263803/10000000000:ℝ))⁻¹ := Real.exp_neg _
    _ ≤ (999574/1000000:ℝ) := by
      rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have := Real.add_one_le_exp (4263803/10000000000:ℝ)
      linarith

theorem q_pow_upper (t:ℝ) (ht:1≤t) : q C t^100001 ≤ (3/8:ℝ)^42 := by
  unfold q
  rw [← Real.exp_nat_mul]
  apply le_trans _ exp_neg_42_upper
  apply Real.exp_le_exp.mpr
  have hcl := FearlessMomentGrid.scale_interval.1
  have hCt : (4263803/10000000000:ℝ) ≤ C*t := by nlinarith [mul_nonneg Cpos.le (sub_nonneg.mpr ht)]
  norm_num
  linarith

theorem uniform_fourier_tail (t:ℝ) (ht:1≤t) : tail (q C t) 100001 ≤ (1/10000:ℝ) := by
  let r := q C t
  have hr : 0≤r := (Real.exp_pos _).le
  have hq : r ≤ (999574/1000000:ℝ) := q_upper t ht
  have hr1 : r≤1 := hq.trans (by norm_num)
  have hd : (426/1000000:ℝ) ≤ 1-r := by linarith
  have hp := q_pow_upper t ht
  have hden : 0<1-r := by linarith
  have h1 : (100001:ℝ)^2/(1-r) ≤ 100001^2/(426/1000000:ℝ) :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) hd
  have h2 : (2*(100001:ℝ)*r)/(1-r)^2 ≤ (2*100001)/(426/1000000:ℝ)^2 := by
    apply div_le_div₀
    · positivity
    · linarith
    · norm_num
    · exact pow_le_pow_left₀ (by norm_num) hd _
  have h3 : r*(1+r)/(1-r)^3 ≤ 2/(426/1000000:ℝ)^3 := by
    apply div_le_div₀
    · positivity
    · nlinarith [mul_nonneg hr (sub_nonneg.mpr hr1)]
    · norm_num
    · exact pow_le_pow_left₀ (by norm_num) hd _
  unfold tail
  change r^100001 * ((100001:ℝ)^2/(1-r)+2*100001*r/(1-r)^2+r*(1+r)/(1-r)^3) ≤ _
  calc
    _ ≤ (3/8:ℝ)^42*(100001^2/(426/1000000:ℝ)+2*100001/(426/1000000:ℝ)^2+2/(426/1000000:ℝ)^3) := by
      apply mul_le_mul hp (add_le_add (add_le_add h1 h2) h3)
      · positivity
      · positivity
    _ ≤ _ := by norm_num

theorem remote_integral_tail (T:ℝ) (hT:200000≤T) :
    |∫ t in Ioi T, Real.log t^3*F t| ≤ 1 := by
  have hcl := FearlessMomentGrid.scale_interval.1
  have hCt : (4263803/10000000000:ℝ)*200000 ≤ C*T := by
    exact mul_le_mul hcl hT (by norm_num) Cpos.le
  have hq : q C T≤1/2 := by
    calc
      q C T ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 3/8 := exp_neg_one_upper
      _ ≤ _ := by norm_num
  have he : Real.exp (-(C*T/2)) ≤ (3/8:ℝ)^42 := by
    exact (Real.exp_le_exp.mpr (by linarith : -(C*T/2) ≤ -42)).trans exp_neg_42_upper
  have hp : (4263803/10000000000:ℝ)^4 ≤ C^4 := pow_le_pow_left₀ (by norm_num) hcl _
  calc
    _ ≤ 1152/C^4*Real.exp (-(C*T/2)) := tail_bound T (by linarith) hq
    _ ≤ 1152/(4263803/10000000000:ℝ)^4*(3/8:ℝ)^42 := by
      apply mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp) he
      · positivity
      · positivity
    _ ≤ _ := by norm_num

#print axioms uniform_fourier_tail
#print axioms remote_integral_tail
end FearlessTailNumeric
