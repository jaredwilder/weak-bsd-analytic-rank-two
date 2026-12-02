import SharpHeat
import RationalExpSharpCore
/-!
Second-order actual universal heat theorem. Rational 33-term exp(-1/2)
Leibniz bound is checked in Lean's kernel by exact rational computation,
then exponentiation gives exp(-2)<7/50. The 1-index infinite quadratic
Euler tail is <q for all 0<q<=7/50. Therefore ALL RATIONAL ELLIPTIC
L-SERIES HEAT have positive real part for ct>=2, not merely 3 or 64.
-/
namespace GPT6SharpHeat
open GPT6WitnessBridge FearlessSeriesBracket
set_option maxRecDepth 20000
set_option maxHeartbeats 100000000

theorem exp_neg_half_le_sixtyone_hundred :
    Real.exp (-(1/2:ℝ)) ≤ (61/100:ℝ) := by
  have h := (exp_neg_alternating33_34_sharp (1/2:ℝ)
    (by norm_num) (by norm_num)).2
  have hc : expTaylor33Q (-(1/2:ℚ)) ≤ (61/100:ℚ) := by
    norm_num [expTaylor33Q, Finset.sum_range_succ]
  have hcr : (expTaylor33 (-(1/2:ℝ))) ≤ (61/100:ℝ) := by
    have hh := (Rat.cast_le (K := ℝ)).mpr hc
    rw [expTaylor33Q_cast] at hh
    simpa using hh
  exact h.trans hcr

theorem exp_neg_two_le_seven_fifty :
    Real.exp (-(2:ℝ)) ≤ (7/50:ℝ) := by
  have hh := exp_neg_half_le_sixtyone_hundred
  have hp : (0:ℝ) ≤ Real.exp (-(1/2:ℝ)) := (Real.exp_pos _).le
  have hpow : Real.exp (-(1/2:ℝ))^4 ≤ (61/100:ℝ)^4 :=
    pow_le_pow_left₀ hp hh 4
  have hrat : (61/100:ℝ)^4 ≤ (7/50:ℝ) := by norm_num
  have heq : Real.exp (-(2:ℝ)) = Real.exp (-(1/2:ℝ))^4 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  rw [heq]
  exact hpow.trans hrat

theorem exp_neg_le_seven_fifty_of_ge_two
    (x : ℝ) (hx : 2 ≤ x) :
    Real.exp (-x) ≤ (7/50:ℝ) := by
  calc
    Real.exp (-x) ≤ Real.exp (-(2:ℝ)) :=
      Real.exp_le_exp.mpr (neg_le_neg hx)
    _ ≤ 7/50 := exp_neg_two_le_seven_fifty

theorem quadratic_geometric_tail_lt_q_of_seven_fifty (q : ℝ)
    (hq : 0 < q) (hqb : q ≤ (7/50:ℝ)) :
    FearlessSeriesBracket.tail q 2 < q := by
  have hden : 0 < 1-q := by linarith
  have hden2 : 0 < (1-q)^2 := pow_pos hden _
  have hden3 : 0 < (1-q)^3 := pow_pos hden _
  have hbase : (43/50:ℝ) ≤ 1-q := by linarith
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
  have hstrict : 7*q^2 < q := by
    nlinarith [mul_nonneg hq.le (sub_nonneg.mpr hqb)]
  exact htail.trans_lt hstrict

theorem every_rational_elliptic_real_heat_positive_ct_two
    (E : WeierstrassCurve ℚ) (c t : ℝ) (hct : 2 ≤ c*t) :
    0 < FearlessSeriesBracket.series
      (fun k : ℕ => ((E.LFunction (k+1)):ℝ)) c t := by
  let a : ℕ → ℝ := fun k => ((E.LFunction (k+1)):ℝ)
  let q := FearlessSeriesBracket.q c t
  have ha : ∀ k : ℕ, |a k| ≤ ((k:ℝ)+1)^2 := by
    intro k
    simpa only [a, Nat.cast_add, Nat.cast_one] using
      FearlessGlobal.elliptic_coefficient_bound E (k+1)
  have ha0 : a 0 = 1 := by
    change ((E.LFunction 1:ℝ)) = 1
    exact_mod_cast (WeierstrassCurve.LFunction_isMultiplicative E).map_one
  have hq : 0 < q := Real.exp_pos _
  have hb : q ≤ (7/50:ℝ) :=
    exp_neg_le_seven_fifty_of_ge_two (c*t) hct
  have hlt : q < 1 := by linarith
  have htailbound := quadratic_geometric_tail_lt_q_of_seven_fifty q hq hb
  have htail := FearlessSeriesBracket.series_tail a ha hq.le hlt 1
  have hp : (∑ k ∈ Finset.range 1, a k*q^(k+1)) = q := by
    simp [ha0]
  rw [hp] at htail
  have hle : -(FearlessSeriesBracket.tail q 2) ≤
      FearlessSeriesBracket.series a c t-q := by
    simpa only [FearlessSeriesBracket.series, q] using (abs_le.mp htail).1
  linarith

theorem every_rational_elliptic_complex_heat_positive_ct_two
    (E : WeierstrassCurve ℚ) (c t : ℝ)
    (hc : 0 < c) (ht : 0 < t) (hct : 2 ≤ c*t) :
    0 < (FearlessUniversalMellin.heat E c t).re := by
  rw [← GPT6UniversalHeatTail.real_elliptic_heat_eq_complex_actual]
  simpa only [Complex.ofReal_re, GPT6UniversalHeatTail.realEllipticHeat] using
    every_rational_elliptic_real_heat_positive_ct_two E c t hct

#print axioms exp_neg_half_le_sixtyone_hundred
#print axioms exp_neg_two_le_seven_fifty
#print axioms quadratic_geometric_tail_lt_q_of_seven_fifty
#print axioms every_rational_elliptic_complex_heat_positive_ct_two
end GPT6SharpHeat
