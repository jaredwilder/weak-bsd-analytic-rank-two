import UniformE2605Tail
import FearlessTail3
import Mathlib
/-!
FAR TAIL CLOSE: a purely kernel-checked bound
 |∫_{T}^{∞} log(t)^3 * F_2605(t) dt| < 1 for every T ≥ 200000.
Unlike floating-point or external rational certificates, this proof is
completely analytic and depends only on the already audited E2605 heat
series and a single kernel-decided finite inequality involving 689^192.
-/
namespace GPT6Strike
open FearlessExplicit2605 FearlessExplicitClose FearlessSeriesBracket
open MeasureTheory Set Real
set_option maxHeartbeats 10000000
set_option maxRecDepth 10000

private theorem rational_far_power :
    (1152:ℝ)*2350^4 < ((689:ℝ)/564)^192 := by
  have hNat : (1152:ℕ)*2350^4 * 564^192 < 689^192 := by decide
  have hReal : (1152:ℝ)*2350^4*564^192 < (689:ℝ)^192 := by
    exact_mod_cast hNat
  rw [div_pow]
  apply (lt_div_iff₀ (by positivity)).mpr
  simpa only [mul_assoc] using hReal

private theorem c_lower_far : (1/2350:ℝ) ≤ C := by
  have h := GPT6Audit.E2605_explicit_scale_bounds.1
  norm_num at h ⊢
  linarith

/-- Beyond t=200000, the *entire remaining third heat moment* has
absolute value <1, by elementary exp bounds and the integrable majorant. -/
theorem E2605_far_integral_abs_lt_one (T : ℝ) (hT : 200000 ≤ T) :
    |∫ t in Ioi T, Real.log t^3 * F t| < 1 := by
  have hc : (0:ℝ) < C := Cpos
  have hTp : (0:ℝ) < T := by linarith
  have hCT : (200000/2350:ℝ) ≤ C*T := by
    have h := mul_le_mul c_lower_far hT
      (by norm_num : 0 ≤ (200000:ℝ)) hc.le
    simpa [div_eq_mul_inv, mul_comm] using h
  have hCT1 : (1:ℝ) ≤ C*T := by linarith
  have hExp2 : (2:ℝ) ≤ Real.exp (C*T) := by
    linarith [Real.add_one_le_exp (C*T)]
  have hq : FearlessSeriesBracket.q C T ≤ 1/2 := by
    have h := inv_anti₀ (by norm_num : (0:ℝ)<2) hExp2
    simpa [FearlessSeriesBracket.q, Real.exp_neg] using h
  have hTail := FearlessTail3.tail_bound T (by linarith) hq
  have hBase : (689:ℝ)/564 ≤ 1+C*T/384 := by
    have h : (689:ℝ)/564 = 1 + (200000/2350:ℝ)/384 := by norm_num
    rw [h]
    linarith
  have hExp1 : 1+C*T/384 ≤ Real.exp (C*T/384) := by
    simpa [add_comm] using Real.add_one_le_exp (C*T/384)
  have hPow : ((689:ℝ)/564)^192 ≤ Real.exp (C*T/2) := by
    calc
      _ ≤ (1+C*T/384)^192 :=
        pow_le_pow_left₀ (by norm_num) hBase _
      _ ≤ (Real.exp (C*T/384))^192 :=
        pow_le_pow_left₀ (by positivity) hExp1 _
      _ = Real.exp (C*T/2) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
  have hC4 : (1152:ℝ)/C^4 ≤ 1152*2350^4 := by
    calc
      _ ≤ 1152/((1/2350:ℝ)^4) := by gcongr; exact c_lower_far
      _ = 1152*2350^4 := by norm_num
  have hInv : Real.exp (-(C*T/2)) ≤ (((689:ℝ)/564)^192)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by positivity) hPow
  have hMul := mul_le_mul hC4 hInv
    (by positivity : 0 ≤ Real.exp (-(C*T/2)))
    (by positivity : 0 ≤ (1152:ℝ)*2350^4)
  have hfinal : (1152:ℝ)*2350^4 * (((689:ℝ)/564)^192)⁻¹ < 1 := by
    change (1152:ℝ)*2350^4 / (((689:ℝ)/564)^192) < 1
    apply (div_lt_iff₀ (by positivity)).mpr
    simpa only [one_mul] using rational_far_power
  exact (hTail.trans hMul).trans_lt hfinal

/-- Directly usable lower bound for the previously abstract far tail. -/
theorem E2605_far_integral_ge_neg_one (T : ℝ) (hT : 200000 ≤ T) :
    -1 ≤ ∫ t in Ioi T, Real.log t^3 * F t :=
  le_of_lt (abs_lt.mp (E2605_far_integral_abs_lt_one T hT)).1

#print axioms E2605_far_integral_abs_lt_one
#print axioms E2605_far_integral_ge_neg_one
end GPT6Strike
