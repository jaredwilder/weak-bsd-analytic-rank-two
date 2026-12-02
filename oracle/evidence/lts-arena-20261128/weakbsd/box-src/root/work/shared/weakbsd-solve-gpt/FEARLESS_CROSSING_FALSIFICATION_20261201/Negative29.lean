import Explicit29
import OneDimensionalCM
/-! Genuine negative E29 half-heat value via exact finite CM sum and
a uniform true infinite tail. No floating-point proof premise. -/
namespace FearlessNegative29
open FearlessPrimeFamily FearlessUniversalMomentBound FearlessExplicitUniversalBound
open FearlessSeriesBracket FearlessExplicit29
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 20000

def fast (n:ℕ) : ℤ := jacobiSym (n:ℤ) 29 * GPT6FastE2605.hcOneDimSqrt n

theorem fast_eq (n:ℕ) (hn:n≠0) : (W 29).LFunction n=fast n := by
  have h := FearlessPrimeCoeff.En_coeff_match 29 (by decide) (by decide) n hn
  rw [E32_LFunction_eq_hc,GPT6FastE2605.true_original_hc_equals_one_dimensional] at h
  exact h

def prefixQ : ℚ := ∑ k ∈ Finset.range 128, (fast (k+1):ℚ)*(9/10:ℚ)^(k+1)

theorem prefix_neg : prefixQ < -(34/100:ℚ) := by
  decide +kernel

theorem neg_q :
    (∑' k:ℕ, ((W 29).LFunction (k+1):ℝ)*(9/10:ℝ)^(k+1))<0 := by
  have h := series_tail (a (W 29)) (a_bound (W 29)) (r:=9/10)
    (by norm_num) (by norm_num) 128
  have he : (∑ k ∈ Finset.range 128, a (W 29) k*(9/10:ℝ)^(k+1))=(prefixQ:ℝ) := by
    unfold prefixQ
    push_cast
    apply Finset.sum_congr rfl
    intro k hk
    rw [a,fast_eq _ (by omega)]
  rw [he] at h
  have hpre : (prefixQ:ℝ)< -(34/100:ℝ) := by
    have hh := (Rat.cast_lt (K:=ℝ)).mpr prefix_neg
    push_cast at hh
    exact hh
  have htail : tail (9/10:ℝ) 129 < 24/100 := by norm_num [tail]
  change (∑' k:ℕ, a (W 29) k*(9/10:ℝ)^(k+1))<0
  have hh := (abs_le.mp h).2
  change _ ≤ tail (9/10:ℝ) 129 at hh
  linarith

theorem scale_small : C < 1/10 := by
  unfold C
  have hpi := Real.pi_lt_four
  have hs : (80:ℝ)<Real.sqrt (2*((4*29:ℕ):ℝ)^2) := by
    apply (Real.lt_sqrt (by norm_num)).mpr
    norm_num
  apply (div_lt_iff₀ (Real.sqrt_pos.mpr (by positivity))).mpr
  calc
    2*Real.pi < (1/10:ℝ)*80 := by linarith
    _ < _ := mul_lt_mul_of_pos_left hs (by norm_num)

noncomputable def T : ℝ := -Real.log (9/10)/C

theorem T_gt : 1<T := by
  unfold T
  apply (lt_div_iff₀ Cpos).mpr
  have hh := Real.log_le_sub_one_of_pos (show (0:ℝ)<9/10 by norm_num)
  linarith [scale_small]

theorem negative_heat : FearlessUniversalMomentBound.F (W 29) C T<0 := by
  have hq : q C T = 9/10 := by
    unfold q T
    rw [show -(C*(-Real.log (9/10)/C))=Real.log (9/10) by field_simp [Cpos.ne']]
    exact Real.exp_log (by norm_num)
  rw [F_eq (W 29) C T Cpos (zero_lt_one.trans T_gt),series,hq]
  exact neg_q

#print axioms fast_eq
#print axioms prefix_neg
#print axioms neg_q
#print axioms scale_small
#print axioms T_gt
#print axioms negative_heat
end FearlessNegative29
