import E2605Tail71679
import CoarseQBridge
import ActualEulerTail
/-!
CERTIFIED TWO-REGIME ACTUAL E2605 FOURIER TAIL with only 25000
rather than 100000 original coefficients. The tail bound is <=10000
for all t>=1 (sufficient for first coarse interval), and <=1/10000
for all t>=the second original panel node (~2.8003). This uses the
proved true linear bound |a_n(E2605)| <= 6n, exact rational power
certificates, and monotonicity of the actual heat exponential.
No external numerical axiom, GZK or arithmetic table assumed.
-/
namespace GPT6Fast25K
open Real FearlessSquarefreeAnalytic GPT6CloseActualEuler GPT6CloseGrid
open FearlessExplicit2605 FearlessSeriesBracket GPT6FastHarness
open GPT6WitnessBridge GPT6Adaptive21 Finset
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem rational_pow1024 :
    ((999574:ℝ)/1000000)^1024 ≤ (1293/2000:ℝ) := by
  have hn : (2000:ℕ)*999574^1024 ≤ 1293*1000000^1024 := by decide +kernel
  have hh : (2000:ℝ)*999574^1024 ≤ 1293*1000000^1024 := by exact_mod_cast hn
  rw [div_pow]
  apply (div_le_iff₀ (by positivity : (0:ℝ)<1000000^1024)).mpr
  have heq : ((1293/2000:ℝ))*1000000^1024 =
      (1293:ℝ)*1000000^1024/2000 := by ring
  rw [heq]
  exact (le_div_iff₀ (by norm_num : (0:ℝ)<2000)).mpr (by
    simpa only [mul_comm, mul_left_comm, mul_assoc] using hh)

private theorem rational_pow425 :
    ((999574:ℝ)/1000000)^425 ≤ (167/200:ℝ) := by
  have hn : (200:ℕ)*999574^425 ≤ 167*1000000^425 := by decide +kernel
  have hh : (200:ℝ)*999574^425 ≤ 167*1000000^425 := by exact_mod_cast hn
  rw [div_pow]
  apply (div_le_iff₀ (by positivity : (0:ℝ)<1000000^425)).mpr
  have heq : ((167/200:ℝ))*1000000^425 =
      (167:ℝ)*1000000^425/200 := by ring
  rw [heq]
  exact (le_div_iff₀ (by norm_num : (0:ℝ)<200)).mpr (by
    simpa only [mul_comm, mul_left_comm, mul_assoc] using hh)

private theorem rational_small_pow1024 :
    ((99881:ℝ)/100000)^1024 ≤ (3/10:ℝ) := by
  have hn : (10:ℕ)*99881^1024 ≤ 3*100000^1024 := by decide +kernel
  have hh : (10:ℝ)*99881^1024 ≤ 3*100000^1024 := by exact_mod_cast hn
  rw [div_pow]
  apply (div_le_iff₀ (by positivity : (0:ℝ)<100000^1024)).mpr
  have heq : ((3/10:ℝ))*100000^1024 =
      (3:ℝ)*100000^1024/10 := by ring
  rw [heq]
  exact (le_div_iff₀ (by norm_num : (0:ℝ)<10)).mpr (by
    simpa only [mul_comm, mul_left_comm, mul_assoc] using hh)

private theorem near_one_bound (r:ℝ) (hr0:0≤r)
    (hr : r ≤ (999574/1000000:ℝ)) :
    linearTail r 25001 ≤ (10000:ℝ) := by
  have hr1 : r<1 := by linarith
  have hd : 0<1-r := by linarith
  have hden : (1/2500:ℝ) ≤ 1-r := by linarith
  have hInv : (1:ℝ) ≤ 2500*(1-r) := by nlinarith
  have hpow1024 : r^1024 ≤ (1293/2000:ℝ) :=
    (pow_le_pow_left₀ hr0 hr 1024).trans rational_pow1024
  have hpow425 : r^425 ≤ (167/200:ℝ) :=
    (pow_le_pow_left₀ hr0 hr 425).trans rational_pow425
  have hQpow : r^25001 ≤ (1293/2000:ℝ)^24 * (167/200:ℝ) := by
    have h24 := pow_le_pow_left₀ (pow_nonneg hr0 1024) hpow1024 24
    calc
      r^25001 = (r^1024)^24 * r^425 := by rw [←pow_mul, ←pow_add]
      _ ≤ (1293/2000:ℝ)^24 * (167/200:ℝ) :=
        mul_le_mul h24 hpow425 (pow_nonneg hr0 _) (by positivity)
  have hP1 : (25001:ℝ)/(1-r) ≤ 25001*2500 := by
    apply (div_le_iff₀ hd).mpr
    nlinarith
  have hP2 : r/(1-r)^2 ≤ (2500:ℝ)^2 := by
    apply (div_le_iff₀ (pow_pos hd 2)).mpr
    have hh : (1:ℝ) ≤ (2500*(1-r))^2 := by
      simpa only [one_pow] using
        (pow_le_pow_left₀ (by norm_num) hInv 2)
    nlinarith
  have hiNN : (0:ℝ) ≤ 25001/(1-r)+r/(1-r)^2 := by positivity
  have hi : (25001:ℝ)/(1-r)+r/(1-r)^2 ≤
      25001*2500+(2500:ℝ)^2 := by linarith
  calc
    linearTail r 25001 =
      6*r^25001*(25001/(1-r)+r/(1-r)^2) := rfl
    _ ≤ 6*((1293/2000:ℝ)^24*(167/200:ℝ))*
           (25001*2500+(2500:ℝ)^2) := by gcongr
    _ ≤ 10000 := by norm_num

private theorem q_second_original_node_upper :
    FearlessSeriesBracket.q FearlessExplicit2605.C (node 1) ≤
       (99881/100000:ℝ) := by
  have h := (node_q_01).2
  have hn : ((qHi 1:ℕ):ℝ)/(FearlessGridWitness.S:ℝ) ≤
      (99881/100000:ℝ) := by
    norm_num [qHi,qHighList,FearlessGridWitness.S]
  exact h.trans hn

private theorem second_regime_bound (r:ℝ) (hr0:0≤r)
    (hr : r ≤ (99881/100000:ℝ)) :
    linearTail r 25001 ≤ (1/10000:ℝ) := by
  have hr1 : r<1 := by linarith
  have hd : 0<1-r := by linarith
  have hInv : (1:ℝ) ≤ 1000*(1-r) := by nlinarith
  have hpow1024 : r^1024 ≤ (3/10:ℝ) :=
    (pow_le_pow_left₀ hr0 hr 1024).trans rational_small_pow1024
  have hq1 : r ≤ 1 := by linarith
  have hpow425 : r^425 ≤ 1 := (pow_le_one₀ hr0 hq1)
  have hQpow : r^25001 ≤ (3/10:ℝ)^24 := by
    have h24 := pow_le_pow_left₀ (pow_nonneg hr0 1024) hpow1024 24
    calc
      r^25001 = (r^1024)^24 * r^425 := by rw [←pow_mul, ←pow_add]
      _ ≤ (3/10:ℝ)^24 * 1 :=
        mul_le_mul h24 hpow425 (pow_nonneg hr0 425) (by positivity)
      _ = _ := by ring
  have hP1 : (25001:ℝ)/(1-r) ≤ 25001*1000 := by
    apply (div_le_iff₀ hd).mpr
    nlinarith
  have hP2 : r/(1-r)^2 ≤ (1000:ℝ)^2 := by
    apply (div_le_iff₀ (pow_pos hd 2)).mpr
    have hh : (1:ℝ) ≤ (1000*(1-r))^2 := by
      simpa only [one_pow] using
        (pow_le_pow_left₀ (by norm_num) hInv 2)
    nlinarith
  have hiNN : (0:ℝ) ≤ 25001/(1-r)+r/(1-r)^2 := by positivity
  have hi : (25001:ℝ)/(1-r)+r/(1-r)^2 ≤
      25001*1000+(1000:ℝ)^2 := by linarith
  calc
    linearTail r 25001 =
      6*r^25001*(25001/(1-r)+r/(1-r)^2) := rfl
    _ ≤ 6*(3/10:ℝ)^24 *
           (25001*1000+(1000:ℝ)^2) := by gcongr
    _ ≤ (1/10000:ℝ) := by norm_num

/-- The TRUE elliptic E2605 25000-term uniform tail bound for all t>=1. -/
theorem actual_E2605_tail_25k_from_one
    (t:ℝ) (ht:1≤t) :
    |FearlessExplicit2605.F t -
      (∑ n ∈ GPT6CloseActualEuler.selected 25000,
        GPT6CloseGrid.approx GPT6CloseActualEuler.a
          FearlessExplicit2605.C t n)| ≤ (10000:ℝ) := by
  have hc := FearlessExplicit2605.Cpos
  have h := true_E2605_linear_fourier_tail
      FearlessExplicit2605.C t hc (by linarith) 25000
  change |FearlessSeriesBracket.series eCoeffs FearlessExplicit2605.C t -
    (∑ k ∈ Finset.range 25000,
      eCoeffs k*(FearlessSeriesBracket.q FearlessExplicit2605.C t)^(k+1))|
       ≤ linearTail _ _ at h
  rw [←GPT6CloseActualEuler.F_eq_generic_series t,
      ←GPT6CloseActualEuler.finite_prefix_matches 25000 t] at h
  have hq : FearlessSeriesBracket.q FearlessExplicit2605.C t ≤
      (999574/1000000:ℝ) := E2605_q_near_one_upper t ht
  exact h.trans (near_one_bound _ (Real.exp_pos _).le hq)

/-- The SAME actual 25000-term series is accurate to 1e-4 for all t
beyond the second (t≈2.8003) original coarse grid node. -/
theorem actual_E2605_tail_25k_after_second_node
    (t:ℝ) (ht:node 1≤t) :
    |FearlessExplicit2605.F t -
      (∑ n ∈ GPT6CloseActualEuler.selected 25000,
        GPT6CloseGrid.approx GPT6CloseActualEuler.a
          FearlessExplicit2605.C t n)| ≤ (1/10000:ℝ) := by
  have hc := FearlessExplicit2605.Cpos
  have hOne : (1:ℝ) ≤ node 1 := by
    rw [←node_start]
    exact node_mono (Nat.zero_le 1)
  have h := true_E2605_linear_fourier_tail
      FearlessExplicit2605.C t hc (by linarith) 25000
  change |FearlessSeriesBracket.series eCoeffs FearlessExplicit2605.C t -
    (∑ k ∈ Finset.range 25000,
      eCoeffs k*(FearlessSeriesBracket.q FearlessExplicit2605.C t)^(k+1))|
       ≤ linearTail _ _ at h
  rw [←GPT6CloseActualEuler.F_eq_generic_series t,
      ←GPT6CloseActualEuler.finite_prefix_matches 25000 t] at h
  have hq : FearlessSeriesBracket.q FearlessExplicit2605.C t ≤
      (99881/100000:ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left ht hc.le
    have hNeg := neg_le_neg hmul
    exact (Real.exp_le_exp.mpr hNeg).trans q_second_original_node_upper
  exact h.trans (second_regime_bound _ (Real.exp_pos _).le hq)

#print axioms near_one_bound
#print axioms second_regime_bound
#print axioms actual_E2605_tail_25k_from_one
#print axioms actual_E2605_tail_25k_after_second_node
end GPT6Fast25K
