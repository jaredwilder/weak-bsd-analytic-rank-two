import TailMonotone
import ActualEulerTail
import Audited2605Scale
import Mathlib
/-!
Full Cauchy tail certificate for the *actual* E2605 L-function heat series.
No external numerical arithmetic: one 1700th-power integer inequality is checked
by Lean's kernel using `decide`. Using logarithm-free elementary bounds, it gives
a UNIFORM rational error 1/10000 on the entire t>=1 integration range
for the first 100000 terms. Not a complete BSD theorem.
-/
namespace GPT6Strike
open FearlessSeriesBracket GPT6CloseActualEuler GPT6CloseGrid
open FearlessExplicit2605
set_option maxHeartbeats 10000000
set_option maxRecDepth 10000

private theorem rational_pow_base :
    ((2350 : ℝ) / 2351)^1700 < 1/2 := by
  have hNat : (2 : ℕ) * 2350^1700 < 2351^1700 := by decide
  have h : (2:ℝ)*(2350:ℝ)^1700 < (2351:ℝ)^1700 := by exact_mod_cast hNat
  let A : ℝ := (2350:ℝ)^1700
  let B : ℝ := (2351:ℝ)^1700
  have hAB : 2*A < B := h
  have hs : A < (1/2:ℝ)*B := by
    calc
      A = (1/2:ℝ)*(2*A) := by ring
      _ < (1/2:ℝ)*B := mul_lt_mul_of_pos_left hAB (by norm_num)
  rw [div_pow]
  change A/B < (1/2:ℝ)
  exact (div_lt_iff₀ (by dsimp [B]; positivity)).mpr hs

private theorem rational_pow_100001 :
    ((2350:ℝ)/2351)^100001 ≤ (1/2:ℝ)^58 := by
  let r : ℝ := 2350/2351
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 := by dsimp [r]; norm_num
  have hp : r^1700 ≤ (1/2:ℝ) := rational_pow_base.le
  have hpow : (r^1700)^58 ≤ (1/2:ℝ)^58 :=
    pow_le_pow_left₀ (by positivity) hp _
  have hsmall : r^1401 ≤ 1 := pow_le_one₀ hr0 hr1
  have hmul : r^(1700*58) ≤ (1/2:ℝ)^58 := by
    rw [pow_mul]
    exact hpow
  calc
    ((2350:ℝ)/2351)^100001 = r^(1700*58) * r^1401 := by
      change r^100001 = _
      rw [←pow_add]
    _ ≤ ((1/2:ℝ)^58)*1 :=
      mul_le_mul hmul hsmall (pow_nonneg hr0 _) (by positivity)
    _ = (1/2:ℝ)^58 := by ring

private theorem rational_tail_bound :
    FearlessSeriesBracket.tail ((2350:ℝ)/2351) 100001 < 1/10000 := by
  let r : ℝ := 2350/2351
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := by dsimp [r]; norm_num
  have hfactor :
    ((100001:ℝ)^2 / (1-r) + 2*100001*r/(1-r)^2 +
      r*(1+r)/(1-r)^3) ≤ 25000000000000 := by
    dsimp [r]
    norm_num
  have hpow : r^100001 ≤ (1/2:ℝ)^58 := rational_pow_100001
  have hmul := mul_le_mul hpow hfactor
    (by positivity : 0 ≤ (100001:ℝ)^2 / (1-r) + 2*100001*r/(1-r)^2 + r*(1+r)/(1-r)^3)
    (by positivity : 0 ≤ (1/2:ℝ)^58)
  have hsmall : (1/2:ℝ)^58 * (25000000000000:ℝ) < 1/10000 := by norm_num
  have hmul' : FearlessSeriesBracket.tail ((2350:ℝ)/2351) 100001 ≤
      (1/2:ℝ)^58 * 25000000000000 := by
    simpa [FearlessSeriesBracket.tail, r] using hmul
  exact lt_of_le_of_lt hmul' hsmall

private theorem c_gt_reciprocal :
    (1/2350:ℝ) < FearlessExplicit2605.C := by
  have h := GPT6Audit.E2605_explicit_scale_bounds.1
  norm_num at h ⊢
  linarith

private theorem q_bound_at_one :
    FearlessSeriesBracket.q FearlessExplicit2605.C 1 ≤ (2350:ℝ)/2351 := by
  have hC := c_gt_reciprocal
  have he : (2351:ℝ)/2350 ≤ Real.exp FearlessExplicit2605.C := by
    have h := Real.add_one_le_exp FearlessExplicit2605.C
    norm_num at hC ⊢
    linarith
  have hpos : (0:ℝ) < (2351:ℝ)/2350 := by norm_num
  have hInv := inv_anti₀ hpos he
  calc
    FearlessSeriesBracket.q FearlessExplicit2605.C 1 =
      (Real.exp FearlessExplicit2605.C)⁻¹ := by simp [FearlessSeriesBracket.q, Real.exp_neg]
    _ ≤ ((2351:ℝ)/2350)⁻¹ := hInv
    _ = (2350:ℝ)/2351 := by norm_num

/-- The actual E2605 heat Fourier tail after its first 100000 coefficients
is bounded by the fixed rational 0.0001, **uniformly** on t>=1. -/
theorem E2605_uniform_100000_tail (t : ℝ) (ht : 1 ≤ t) :
    |FearlessExplicit2605.F t -
      (∑ n ∈ GPT6CloseActualEuler.selected 100000,
        GPT6CloseGrid.approx GPT6CloseActualEuler.a FearlessExplicit2605.C t n)|
      < (1/10000 : ℝ) := by
  have hq : FearlessSeriesBracket.q FearlessExplicit2605.C t ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C 1 := by
    unfold FearlessSeriesBracket.q
    apply Real.exp_le_exp.mpr
    nlinarith [FearlessExplicit2605.Cpos]
  have hq0 : 0 ≤ FearlessSeriesBracket.q FearlessExplicit2605.C t :=
    (Real.exp_pos _).le
  have hr1 : (2350:ℝ)/2351 < 1 := by norm_num
  have htail := tail_mono 100001 (FearlessSeriesBracket.q FearlessExplicit2605.C t)
    ((2350:ℝ)/2351) hq0 (hq.trans q_bound_at_one) hr1
  have hreal := GPT6CloseActualEuler.actual_E2605_Fourier_tail 100000 t
    (lt_of_lt_of_le (by norm_num) ht)
  exact (hreal.trans htail).trans_lt rational_tail_bound

#print axioms E2605_uniform_100000_tail
end GPT6Strike
