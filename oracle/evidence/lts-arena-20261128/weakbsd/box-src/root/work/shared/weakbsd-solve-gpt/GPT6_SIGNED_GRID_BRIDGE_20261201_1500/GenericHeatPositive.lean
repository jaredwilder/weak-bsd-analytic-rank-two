import TailPositiveRational
/-!
Universal REAL analytic first-coefficient domination, not limited to
the CM curve E2605: every complex-looking but real-valued Dirichlet
heat coefficient sequence with a0=1 and |a_k| <= (k+1)^2 has
strictly positive entire REAL heat series once exp(-ct) <= 1/1000.
All infinitely many terms are rigorously controlled by the exact
quadratic-geometric tail theorem, no numerical truncation.
-/
namespace GPT6SignedBridge
open FearlessSeriesBracket Finset

theorem any_quadratic_bounded_real_heat_positive_for_small_q
    (a : ℕ → ℝ)
    (ha : ∀ k, |a k| ≤ ((k:ℝ)+1)^2)
    (ha0 : a 0 = 1)
    (c t : ℝ)
    (hrPos : 0 < FearlessSeriesBracket.q c t)
    (hrSmall : FearlessSeriesBracket.q c t ≤ (1/1000:ℝ)) :
    0 < FearlessSeriesBracket.series a c t := by
  let r : ℝ := FearlessSeriesBracket.q c t
  have hr1 : r < 1 := lt_of_le_of_lt hrSmall (by norm_num)
  have htailbound := quadratic_tail_lt_q_of_small_q r hrPos hrSmall
  have htail := FearlessSeriesBracket.series_tail a ha hrPos.le hr1 1
  have hfirst :
      (∑ k ∈ Finset.range 1, a k*r^(k+1)) = r := by
    simp [Finset.sum_range_one, ha0]
  rw [hfirst] at htail
  have hle : -(FearlessSeriesBracket.tail r 2) ≤
      FearlessSeriesBracket.series a c t-r := by
    simpa only [FearlessSeriesBracket.series, r] using (abs_le.mp htail).1
  linarith

#print axioms any_quadratic_bounded_real_heat_positive_for_small_q
end GPT6SignedBridge
