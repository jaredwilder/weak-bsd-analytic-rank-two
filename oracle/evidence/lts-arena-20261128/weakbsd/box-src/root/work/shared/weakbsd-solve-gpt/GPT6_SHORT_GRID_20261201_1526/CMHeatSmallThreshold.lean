import CMFirst17Tail
import E2605Prefix17Sign
import E2605NoFarError
/-!
REAL analytic sign barrier for the ENTIRE infinite actual E2605
heat Fourier series, improving c*t >= 3 to c*t >= 4/5 by using
17 genuine kernel-proven coefficients and bounding the entire
infinite coefficient tail from n=18 onwards.
No GZK, BSD, or numerical integration assumption.
-/
namespace GPT6ShortGrid
open GPT6SignedBridge GPT6CloseActualEuler FearlessSeriesBracket Finset
set_option maxHeartbeats 100000000
set_option maxRecDepth 10000

theorem exp_neg_le_half_of_four_fifths (x:ℝ)
    (hx : (4/5:ℝ)≤x) : Real.exp (-x) ≤ (1/2:ℝ) := by
  have he : 1+x/3 ≤ Real.exp (x/3) := by
    simpa only [add_comm] using Real.add_one_le_exp (x/3)
  have hb : (19/15:ℝ) ≤ 1+x/3 := by linarith
  have hp1 : (19/15:ℝ)^3 ≤ (1+x/3)^3 :=
    pow_le_pow_left₀ (by norm_num) hb 3
  have hp2 : (1+x/3)^3 ≤ Real.exp (x/3)^3 :=
    pow_le_pow_left₀ (by linarith) he 3
  have heq : Real.exp (x/3)^3=Real.exp x := by
    rw [pow_succ,pow_two, ←Real.exp_add, ←Real.exp_add]
    congr 1
    ring
  have hnum : (2:ℝ) < (19/15:ℝ)^3 := by norm_num
  have hExp : (2:ℝ) ≤ Real.exp x := by
    rw [heq] at hp2
    linarith
  have hpos : 0<Real.exp x := Real.exp_pos x
  have hInv : 1/Real.exp x ≤ (1/2:ℝ) := by
    apply (div_le_iff₀ hpos).mpr
    nlinarith
  rw [Real.exp_neg]
  simpa only [one_div] using hInv

private theorem actual_17_term_prefix_exact (r : ℝ) :
    (∑ k ∈ Finset.range 17, eCoeffs k * r^(k+1)) =
      r-3*r^9-6*r^13+2*r^17 := by
  have heq : (∑ k ∈ Finset.range 17, eCoeffs k * r^(k+1)) =
      ∑ k ∈ Finset.range 17, (GPT6FixedPoint.expected17 (k+1):ℝ) *
        r^(k+1) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : 1 ≤ k+1 ∧ k+1 ≤ 17 := by
      have hh := Finset.mem_range.mp hk
      omega
    change ((FearlessSquarefreeAnalytic.W 2605).LFunction (k+1):ℝ)*r^(k+1) =
      (GPT6FixedPoint.expected17 (k+1):ℝ)*r^(k+1)
    rw [GPT6FixedPoint.E2605_first_17_coefficients (k+1) hk']
  rw [heq]
  norm_num [Finset.sum_range_succ, GPT6FixedPoint.expected17]
  ring

theorem actual_E2605_entire_F_pos_of_ct_four_fifths (t : ℝ)
    (hct : (4/5:ℝ)≤FearlessExplicit2605.C*t) :
    0 < FearlessExplicit2605.F t := by
  let r : ℝ := FearlessSeriesBracket.q FearlessExplicit2605.C t
  have hr : 0<r := Real.exp_pos _
  have hrHalf : r≤(1/2:ℝ) := by
    unfold r FearlessSeriesBracket.q
    exact exp_neg_le_half_of_four_fifths
      (FearlessExplicit2605.C*t) hct
  have htp : 0<t := by
    have hc : 0 < FearlessExplicit2605.C := FearlessExplicit2605.Cpos
    nlinarith
  have htail := GPT6CloseActualEuler.actual_E2605_Fourier_tail 17 t htp
  rw [GPT6CloseActualEuler.finite_prefix_matches 17 t] at htail
  change |FearlessExplicit2605.F t -
    (∑ k ∈ Finset.range 17, eCoeffs k*r^(k+1))| ≤
      FearlessSeriesBracket.tail r 18 at htail
  rw [actual_17_term_prefix_exact] at htail
  have hLo : -(FearlessSeriesBracket.tail r 18) ≤
      FearlessExplicit2605.F t -
        (r-3*r^9-6*r^13+2*r^17) := (abs_le.mp htail).1
  have hDom := E2605_first17_dominates_full_geometric_tail r hr hrHalf
  linarith

theorem actual_E2605_far_M3_nonnegative_of_ct_four_fifths
    (T : ℝ) (hT : 1≤T)
    (hct : (4/5:ℝ)≤FearlessExplicit2605.C*T) :
    0 ≤ ∫ t in Set.Ioi T, (Real.log t)^3 * FearlessExplicit2605.F t := by
  apply MeasureTheory.setIntegral_nonneg measurableSet_Ioi
  intro t ht
  have hscale : (4/5:ℝ)≤FearlessExplicit2605.C*t := by
    have hC : 0≤FearlessExplicit2605.C := FearlessExplicit2605.Cpos.le
    have hh := mul_le_mul_of_nonneg_left ht.le hC
    linarith
  have hF := actual_E2605_entire_F_pos_of_ct_four_fifths t hscale
  have hlog : 0≤Real.log t := Real.log_nonneg (hT.trans ht.le)
  exact mul_nonneg (pow_nonneg hlog _) hF.le

#print axioms exp_neg_le_half_of_four_fifths
#print axioms actual_E2605_entire_F_pos_of_ct_four_fifths
#print axioms actual_E2605_far_M3_nonnegative_of_ct_four_fifths
end GPT6ShortGrid
