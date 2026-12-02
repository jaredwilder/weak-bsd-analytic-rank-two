import UniversalComplexHeatPositive
import ActualUniversalComplexHeat
/-!
ALL-RATIONAL-ELLIPTIC SHARP UNIVERSAL REAL HEAT POSITIVITY.
Improves prior c*t>=64 to c*t>=3 by using:
  exp(x)=(exp(x/3))^3 >= (1+x/3)^3 >=8
  q<=1/8; and exact quadratic-geometric Fourier remainder
  tail(q,2) < q for every q in (0,1/8].
No numeric oracle, BSD, GZK, Fricke, or extra axioms.
-/
namespace GPT6SharpHeat
open GPT6SignedBridge FearlessSeriesBracket

theorem exp_ge_eight_of_ge_three (x : ℝ) (hx : 3 ≤ x) :
    (8:ℝ) ≤ Real.exp x := by
  have hdiv : (1:ℝ) ≤ x/3 := by linarith
  have hlin : (2:ℝ) ≤ Real.exp (x/3) := by
    have := Real.add_one_le_exp (x/3)
    linarith
  have hpow : (8:ℝ) ≤ (Real.exp (x/3))^3 := by
    nlinarith [sq_nonneg (Real.exp (x/3)-2)]
  have heq : (Real.exp (x/3))^3 = Real.exp x := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  simpa only [heq] using hpow

theorem exp_neg_le_one_eighth_of_ge_three (x : ℝ) (hx : 3 ≤ x) :
    Real.exp (-x) ≤ (1/8:ℝ) := by
  have h := exp_ge_eight_of_ge_three x hx
  have hp := Real.exp_pos x
  rw [Real.exp_neg]
  have hdiv : (1:ℝ)/Real.exp x ≤ 1/8 := by
    apply (div_le_iff₀ hp).mpr
    nlinarith
  simpa only [one_div] using hdiv

theorem quadratic_geometric_tail_lt_q_of_eighth (q : ℝ)
    (hq : 0 < q) (hqb : q ≤ (1/8:ℝ)) :
    FearlessSeriesBracket.tail q 2 < q := by
  have hden : 0 < 1-q := by linarith
  have hden2 : 0 < (1-q)^2 := pow_pos hden _
  have hden3 : 0 < (1-q)^3 := pow_pos hden _
  have hbase : (7/8:ℝ) ≤ 1-q := by linarith
  have hsq : (1/2:ℝ) ≤ (1-q)^2 := by nlinarith
  have hcube : (1/2:ℝ) ≤ (1-q)^3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hbase)
      (sq_nonneg (1-q))]
  have ha : 4/(1-q) ≤ (5:ℝ) := by
    apply (div_le_iff₀ hden).mpr
    linarith
  have hb : 4*q/(1-q)^2 ≤ (1:ℝ) := by
    apply (div_le_iff₀ hden2).mpr
    nlinarith
  have hc : q*(1+q)/(1-q)^3 ≤ (1:ℝ) := by
    apply (div_le_iff₀ hden3).mpr
    nlinarith
  have hsum : 4/(1-q)+4*q/(1-q)^2+
      q*(1+q)/(1-q)^3 ≤ (7:ℝ) := by linarith
  have hsqpos : 0 ≤ q^2 := sq_nonneg q
  have htail : FearlessSeriesBracket.tail q 2 ≤ 7*q^2 := by
    unfold FearlessSeriesBracket.tail
    norm_num
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hsum hsqpos
  have hstrict : 7*q^2 < q := by nlinarith
  exact htail.trans_lt hstrict

theorem any_real_bounded_heat_positive_of_ct_ge_three
    (a : ℕ → ℝ)
    (ha : ∀ k, |a k| ≤ ((k:ℝ)+1)^2)
    (ha0 : a 0 = 1)
    (c t : ℝ) (hct : 3 ≤ c*t) :
    0 < FearlessSeriesBracket.series a c t := by
  let q := FearlessSeriesBracket.q c t
  have hq : 0 < q := Real.exp_pos _
  have hb : q ≤ (1/8:ℝ) := exp_neg_le_one_eighth_of_ge_three (c*t) hct
  have hlt : q < 1 := by linarith
  have tail := quadratic_geometric_tail_lt_q_of_eighth q hq hb
  have htail := FearlessSeriesBracket.series_tail a ha hq.le hlt 1
  have hp : (∑ k ∈ Finset.range 1, a k*q^(k+1)) = q := by
    simp [ha0]
  rw [hp] at htail
  have hle : -(FearlessSeriesBracket.tail q 2) ≤
      FearlessSeriesBracket.series a c t-q := by
    simpa only [FearlessSeriesBracket.series, q] using (abs_le.mp htail).1
  linarith

theorem every_rational_elliptic_real_heat_positive_ct_three
    (E : WeierstrassCurve ℚ) (c t : ℝ) (hct : 3 ≤ c*t) :
    0 < FearlessSeriesBracket.series
      (fun k : ℕ => ((E.LFunction (k+1)):ℝ)) c t := by
  have ha : ∀ k : ℕ,
      |((E.LFunction (k+1)):ℝ)| ≤ ((k:ℝ)+1)^2 := by
    intro k
    simpa only [Nat.cast_add, Nat.cast_one] using
      FearlessGlobal.elliptic_coefficient_bound E (k+1)
  have h1 : ((E.LFunction (0+1)):ℝ) = 1 := by
    norm_num
    exact_mod_cast (WeierstrassCurve.LFunction_isMultiplicative E).map_one
  exact any_real_bounded_heat_positive_of_ct_ge_three _ ha h1 c t hct

theorem every_rational_elliptic_complex_heat_positive_ct_three
    (E : WeierstrassCurve ℚ) (c t : ℝ)
    (hc : 0 < c) (ht : 0 < t) (hct : 3 ≤ c*t) :
    0 < (FearlessUniversalMellin.heat E c t).re := by
  rw [← GPT6UniversalHeatTail.real_elliptic_heat_eq_complex_actual]
  simpa only [Complex.ofReal_re, GPT6UniversalHeatTail.realEllipticHeat] using
    every_rational_elliptic_real_heat_positive_ct_three E c t hct

#print axioms exp_ge_eight_of_ge_three
#print axioms quadratic_geometric_tail_lt_q_of_eighth
#print axioms every_rational_elliptic_complex_heat_positive_ct_three
end GPT6SharpHeat
