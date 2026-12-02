import ActualUniversalComplexHeat
import TailPositiveRational
import Mathlib
/-!
SOLVE campaign: quantitative universal elliptic Fourier dominance.
Real heat differs by at most 1% from the leading q=exp(-ct) term
once q <= 1/1000. This materially strengthens the peer's
F(t) >= exp(-ct)/2 valid only when ct>=64, giving a 0.99q
bound already at ct>=log 1000.
All curves Q, exact true heat, no Fricke/BSD premise.
-/
namespace GPT6UniversalHeatTail
open FearlessSeriesBracket
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

theorem quadratic_tail_one_percent (r : ℝ)
    (hr : 0 < r) (hrSmall : r ≤ (1/1000:ℝ)) :
    FearlessSeriesBracket.tail r 2 ≤ (1/100:ℝ)*r := by
  have hNon : 0 ≤ r := hr.le
  have hDen : 0 < 1-r := by linarith
  have hBase : (9/10:ℝ) ≤ 1-r := by linarith
  have hCubeBase := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9/10) hBase 3
  have hDen2 : (1/2:ℝ) ≤ (1-r)^2 := by
    have hSq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9/10) hBase 2
    nlinarith
  have hDen3 : (1/2:ℝ) ≤ (1-r)^3 := by nlinarith
  have hb1 : 4/(1-r) ≤ (8:ℝ) := by
    apply (div_le_iff₀ hDen).mpr
    nlinarith
  have hb2 : 4*r/(1-r)^2 ≤ (1:ℝ) := by
    apply (div_le_iff₀ (pow_pos hDen 2)).mpr
    nlinarith
  have hb3 : r*(1+r)/(1-r)^3 ≤ (1:ℝ) := by
    apply (div_le_iff₀ (pow_pos hDen 3)).mpr
    nlinarith
  have hbracket : 4/(1-r)+4*r/(1-r)^2 +
      r*(1+r)/(1-r)^3 ≤ (10:ℝ) := by linarith
  have hBound : FearlessSeriesBracket.tail r 2 ≤ 10*r^2 := by
    unfold FearlessSeriesBracket.tail
    norm_num
    simpa only [mul_comm] using
      mul_le_mul_of_nonneg_left hbracket (sq_nonneg r)
  have hsquare : r^2 ≤ (1/1000:ℝ)*r := by
    nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hrSmall)]
  nlinarith

theorem real_heat_one_percent_of_leading_q
    (a : ℕ → ℝ)
    (ha : ∀ k, |a k| ≤ ((k:ℝ)+1)^2)
    (ha0 : a 0 = 1) (c t : ℝ)
    (hq : FearlessSeriesBracket.q c t ≤ (1/1000:ℝ)) :
    (99/100:ℝ)*FearlessSeriesBracket.q c t ≤
      FearlessSeriesBracket.series a c t ∧
    FearlessSeriesBracket.series a c t ≤
      (101/100:ℝ)*FearlessSeriesBracket.q c t := by
  let r : ℝ := FearlessSeriesBracket.q c t
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by dsimp [r] at *; linarith
  have ht := FearlessSeriesBracket.series_tail a ha hr0.le hr1 1
  have hprefix : (∑ k ∈ Finset.range 1, a k*r^(k+1)) = r := by
    simp [Finset.sum_range_one, ha0]
  have hMain : |FearlessSeriesBracket.series a c t - r| ≤
      FearlessSeriesBracket.tail r 2 := by
    unfold FearlessSeriesBracket.series at ht ⊢
    change |(∑'k:ℕ, a k*r^(k+1)) -
      (∑ k ∈ Finset.range 1, a k*r^(k+1))| ≤
        FearlessSeriesBracket.tail r 2 at ht
    rw [hprefix] at ht
    exact ht
  have htail := quadratic_tail_one_percent r hr0 hq
  constructor <;> linarith [(abs_le.mp hMain).1,(abs_le.mp hMain).2]

theorem actual_universal_elliptic_complex_heat_one_percent
    (W : WeierstrassCurve ℚ) (c t : ℝ)
    (hc : 0 < c) (ht : Real.log 1000 / c ≤ t) :
    (99/100:ℝ)*Real.exp (-(c*t)) ≤
      (FearlessUniversalMellin.heat W c t).re ∧
    (FearlessUniversalMellin.heat W c t).re ≤
      (101/100:ℝ)*Real.exp (-(c*t)) := by
  have hq : FearlessSeriesBracket.q c t ≤ (1/1000:ℝ) := by
    unfold FearlessSeriesBracket.q
    have hct : Real.log 1000 ≤ c*t := by
      simpa only [mul_comm] using (div_le_iff₀ hc).mp ht
    have he := Real.exp_le_exp.mpr (neg_le_neg hct)
    have hh2 : Real.exp (-Real.log (1000:ℝ)) = 1/1000 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ)<1000)]
      norm_num
    simpa only [hh2] using he
  have ha (k : ℕ) : |((W.LFunction (k+1):ℝ))| ≤ ((k:ℝ)+1)^2 := by
    have hh := FearlessGlobal.elliptic_coefficient_bound W (k+1)
    simpa [Nat.cast_add, Nat.cast_one, add_comm,add_left_comm,add_assoc] using hh
  have ha0 : ((W.LFunction (0+1):ℝ)) = 1 := by
    have hh := GPT6WeakBSD.elliptic_LFunction_coeff_one W
    exact_mod_cast hh
  obtain ⟨hl,hu⟩ := real_heat_one_percent_of_leading_q
    (fun k : ℕ => (W.LFunction (k+1):ℝ)) ha ha0 c t hq
  rw [←real_elliptic_heat_eq_complex_actual] at *
  simp only [Complex.ofReal_re] at *
  simpa only [realEllipticHeat, FearlessSeriesBracket.q] using And.intro hl hu

#print axioms quadratic_tail_one_percent
#print axioms real_heat_one_percent_of_leading_q
#print axioms actual_universal_elliptic_complex_heat_one_percent
end GPT6UniversalHeatTail
