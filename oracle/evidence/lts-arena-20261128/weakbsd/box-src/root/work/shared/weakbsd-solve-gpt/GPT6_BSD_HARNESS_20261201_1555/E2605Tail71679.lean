import LinearCMFourierTail
import GeometricTailMono
import Audited2605Scale
import ActualEulerTail
/-!
SOLVE process optimization: exact, kernel-audited actual E2605 heat Fourier
tail under 1/10000 with only 71679 coefficients rather than 100000.
This directly uses the new linear |a_n| <= 6n theorem and a rigorous
rational block-power bound on exp(-C*t) for every t>=1.
The q^1024 inequality is checked in exact rational arithmetic.
-/
namespace GPT6FastHarness
open FearlessSeriesBracket GPT6CloseActualEuler
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem rational_block_power :
    ((999574:ℝ)/1000000)^1024 ≤ (13/20:ℝ) := by
  have hNat : (20:ℕ)*999574^1024 ≤ 13*1000000^1024 := by
    decide +kernel
  have hReal : (20:ℝ)*999574^1024 ≤ 13*1000000^1024 := by
    exact_mod_cast hNat
  rw [div_pow]
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 1000000^1024)).mpr
  calc
    (999574:ℝ)^1024 ≤ (13*1000000^1024)/20 :=
      (le_div_iff₀ (by norm_num : (0:ℝ) < 20)).mpr (by
        calc
          (999574:ℝ)^1024*20 = 20*999574^1024 := by ring
          _ ≤ 13*1000000^1024 := hReal)
    _ = (13/20:ℝ)*1000000^1024 := by ring

theorem E2605_q_near_one_upper (t:ℝ) (ht:1≤t) :
    FearlessSeriesBracket.q FearlessExplicit2605.C t ≤
      (999574/1000000:ℝ) := by
  have hc := GPT6Audit.E2605_explicit_scale_bounds.1
  have htp : 0 ≤ t := by linarith
  have hmul := mul_le_mul_of_nonneg_right hc.le htp
  have hm : (4263803/10000000000:ℝ) ≤
        FearlessExplicit2605.C*t := by nlinarith
  have hExp : 1 + FearlessExplicit2605.C*t ≤
      Real.exp (FearlessExplicit2605.C*t) := by
    simpa only [add_comm] using
      Real.add_one_le_exp (FearlessExplicit2605.C*t)
  have hprod : 1 ≤
       (999574/1000000:ℝ)*Real.exp (FearlessExplicit2605.C*t) := by
    have hh : (1:ℝ) ≤
        (999574/1000000:ℝ)*(1 + FearlessExplicit2605.C*t) := by
      nlinarith
    nlinarith
  have hePos : 0 < Real.exp (FearlessExplicit2605.C*t) := Real.exp_pos _
  change Real.exp (-(FearlessExplicit2605.C*t)) ≤ _
  rw [Real.exp_neg]
  simpa only [one_div] using (div_le_iff₀ hePos).mpr hprod

theorem E2605_linear_tail_71679_small
    (t:ℝ) (ht:1≤t) :
    linearTail (FearlessSeriesBracket.q FearlessExplicit2605.C t)
      71680 ≤ (1/10000:ℝ) := by
  let r : ℝ := FearlessSeriesBracket.q FearlessExplicit2605.C t
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hq := E2605_q_near_one_upper t ht
  change r ≤ (999574/1000000:ℝ) at hq
  have hq1 : r < 1 := by linarith
  have hden : 0 < 1-r := by linarith
  have hdenBound : (1/2500:ℝ) ≤ 1-r := by linarith
  have hInv : (1:ℝ) ≤ 2500*(1-r) := by nlinarith
  have hQpow : r^71680 ≤ (13/20:ℝ)^70 := by
    have hb : r^1024 ≤ (13/20:ℝ) :=
      (pow_le_pow_left₀ hr0 hq 1024).trans rational_block_power
    have hp := pow_le_pow_left₀ (pow_nonneg hr0 1024) hb 70
    calc
      r^71680 = r^(1024*70) := by norm_num
      _ = (r^1024)^70 := by rw [pow_mul]
      _ ≤ (13/20:ℝ)^70 := hp
  have hPart1 : (71680:ℝ)/(1-r) ≤ 71680*2500 := by
    apply (div_le_iff₀ hden).mpr
    nlinarith
  have hPart2 : r/(1-r)^2 ≤ (2500:ℝ)^2 := by
    apply (div_le_iff₀ (pow_pos hden 2)).mpr
    have hh : (1:ℝ) ≤ (2500*(1-r))^2 := by
      simpa only [one_pow] using
        (pow_le_pow_left₀ (by norm_num) hInv 2)
    nlinarith
  have hInnerNN : (0:ℝ) ≤ 71680/(1-r)+r/(1-r)^2 := by positivity
  have hInner : (71680:ℝ)/(1-r)+r/(1-r)^2 ≤
      71680*2500+(2500:ℝ)^2 := by linarith
  calc
    linearTail r 71680 =
      6*r^71680 * (71680/(1-r)+r/(1-r)^2) := rfl
    _ ≤ 6*(13/20:ℝ)^70 *
           (71680*2500+(2500:ℝ)^2) := by
      gcongr
    _ ≤ (1/10000:ℝ) := by norm_num

theorem actual_E2605_Fourier_tail_only_71679
    (t:ℝ) (ht:1≤t) :
    |FearlessExplicit2605.F t -
     (∑ n ∈ GPT6CloseActualEuler.selected 71679,
       GPT6CloseGrid.approx GPT6CloseActualEuler.a
          FearlessExplicit2605.C t n)|
        ≤ (1/10000:ℝ) := by
  have hc := FearlessExplicit2605.Cpos
  have h := true_E2605_linear_fourier_tail
       FearlessExplicit2605.C t hc (by linarith) 71679
  change |FearlessSeriesBracket.series eCoeffs FearlessExplicit2605.C t -
      (∑ k ∈ Finset.range 71679,
         eCoeffs k * (FearlessSeriesBracket.q FearlessExplicit2605.C t)^(k+1))|
     ≤ linearTail _ _ at h
  rw [←GPT6CloseActualEuler.F_eq_generic_series t,
      ←GPT6CloseActualEuler.finite_prefix_matches 71679 t] at h
  exact h.trans (E2605_linear_tail_71679_small t ht)

#print axioms E2605_q_near_one_upper
#print axioms E2605_linear_tail_71679_small
#print axioms actual_E2605_Fourier_tail_only_71679
end GPT6FastHarness
