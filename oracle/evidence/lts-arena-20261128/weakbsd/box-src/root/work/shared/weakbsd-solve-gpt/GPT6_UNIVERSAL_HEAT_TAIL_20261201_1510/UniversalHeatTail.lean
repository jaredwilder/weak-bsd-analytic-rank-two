import FearlessUniversalMellin
import TailPositiveRational
import GPT6Step02FullAnalyticBridge
import FearlessSeriesBracket
import Mathlib
/-!
SOLVE campaign: universal, unconditional eventual positivity of the
ACTUAL elliptic heat Fourier series for every rational elliptic curve.

This strengthens the E2605-specific far-tail theorem from sibling GPT:
at any positive physical heat scale c, all rational elliptic L-series
have first coefficient one and quadratic coefficient bound, so the ENTIRE
infinite real heat is strictly positive whenever exp(-c*t) ≤ 1/1000.

The conclusion is genuinely analytic and universal; it does not assert
BSD, modularity, or a conjectural central-rank equality.
-/
namespace GPT6UniversalHeatTail
open FearlessSeriesBracket
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

noncomputable def realEllipticHeat (W : WeierstrassCurve ℚ)
    (c t : ℝ) : ℝ :=
  FearlessSeriesBracket.series
    (fun k : ℕ => (W.LFunction (k+1) : ℝ)) c t

theorem eventual_positive_of_coefficient_bound
    (a : ℕ → ℝ)
    (ha : ∀ k, |a k| ≤ ((k:ℝ)+1)^2)
    (ha0 : a 0 = 1)
    (c t : ℝ)
    (hq : FearlessSeriesBracket.q c t ≤ (1/1000 : ℝ)) :
    0 < FearlessSeriesBracket.series a c t := by
  let r : ℝ := FearlessSeriesBracket.q c t
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by dsimp [r] at *; linarith
  have hsmall : r ≤ (1/1000:ℝ) := hq
  have htailbound := GPT6SignedBridge.quadratic_tail_lt_q_of_small_q r hr0 hsmall
  have htail := FearlessSeriesBracket.series_tail a ha hr0.le hr1 1
  have hprefix : (∑ k ∈ Finset.range 1, a k*r^(k+1)) = r := by
    simp only [Finset.sum_range_one, Nat.zero_add, pow_one, ha0, one_mul]
  have hle : r ≤ FearlessSeriesBracket.series a c t +
      FearlessSeriesBracket.tail r 2 := by
    unfold FearlessSeriesBracket.series at htail ⊢
    change |(∑'k:ℕ, a k*r^(k+1)) -
       (∑ k ∈ Finset.range 1, a k*r^(k+1))| ≤
          FearlessSeriesBracket.tail r 2 at htail
    rw [hprefix] at htail
    change r ≤ (∑'k:ℕ, a k*r^(k+1)) + FearlessSeriesBracket.tail r 2
    linarith [(abs_le.mp htail).1]
  linarith

theorem eventual_positive_all_rational_elliptic_series
    (W : WeierstrassCurve ℚ) (c t : ℝ)
    (hq : FearlessSeriesBracket.q c t ≤ (1/1000 : ℝ)) :
    0 < realEllipticHeat W c t := by
  unfold realEllipticHeat
  apply eventual_positive_of_coefficient_bound
    (a:=fun k : ℕ => (W.LFunction (k+1) : ℝ))
  · intro k
    have h := FearlessGlobal.elliptic_coefficient_bound W (k+1)
    simpa [Nat.cast_add, Nat.cast_one, add_comm,add_left_comm,add_assoc] using h
  · have h := GPT6WeakBSD.elliptic_LFunction_coeff_one W
    exact_mod_cast h
  · exact hq

/-- Sufficient explicit parameter threshold, scale-sensitive and valid
for EVERY rational elliptic curve: for c>0 and t>0, c*t≥log(1000)
guarantees eventual positivity of the ENTIRE true heat series. -/
theorem eventual_positive_all_rational_elliptic_for_large_t
    (W : WeierstrassCurve ℚ) (c t : ℝ)
    (hc : 0 < c)
    (ht : Real.log 1000 / c ≤ t) :
    0 < realEllipticHeat W c t := by
  have hct : Real.log 1000 ≤ c*t := by
    simpa only [mul_comm] using (div_le_iff₀ hc).mp ht
  have hexp : FearlessSeriesBracket.q c t ≤ (1/1000:ℝ) := by
    unfold FearlessSeriesBracket.q
    have hh : -(c*t) ≤ -(Real.log (1000:ℝ)) := neg_le_neg hct
    have he := Real.exp_le_exp.mpr hh
    have hh2 : Real.exp (-Real.log (1000:ℝ)) = 1 / 1000 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ)<1000)]
      norm_num
    simpa only [hh2] using he
  exact eventual_positive_all_rational_elliptic_series W c t hexp

#print axioms eventual_positive_of_coefficient_bound
#print axioms eventual_positive_all_rational_elliptic_series
#print axioms eventual_positive_all_rational_elliptic_for_large_t
end GPT6UniversalHeatTail
