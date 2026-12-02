
/-- KBK process r18: FIRST 2-ISOGENY DESCENT for E5's partner y² = x³ + 100x. Writing x = m/e² (coprime), the
numerator m is (a POSITIVE divisor g of 100) × square: so α(P) = x mod squares lies in {1, 2, 5, 10}. -/
theorem W100_first_descent (m e Y : ℤ) (hm : m ≠ 0) (hco : IsCoprime m e)
    (h : Y ^ 2 = m * (m ^ 2 + 100 * e ^ 4)) :
    ∃ g s : ℤ, g ∣ 100 ∧ 0 < g ∧ m = g * s ^ 2 := by
  have hdiv : ∀ g : ℤ, g ∣ m → g ∣ (m ^ 2 + 100 * e ^ 4) → g ∣ 100 := by
    intro g hgm hgV
    have h1 : g ∣ 100 * e ^ 4 := by
      have := dvd_sub hgV (Dvd.dvd.mul_left hgm m)
      rwa [show m ^ 2 + 100 * e ^ 4 - m * m = 100 * e ^ 4 by ring] at this
    have hge : IsCoprime g (e ^ 4) := (hco.of_isCoprime_of_dvd_left hgm).pow_right
    exact hge.dvd_of_dvd_mul_right h1
  obtain ⟨g, s, hg, hcase⟩ := square_class_of_mul m (m ^ 2 + 100 * e ^ 4) Y 100 hm h hdiv
  have hV : 0 < m ^ 2 + 100 * e ^ 4 := by positivity
  have hmpos : 0 < m := by
    rcases lt_or_gt_of_ne hm with hlt | hgt
    · nlinarith [sq_nonneg Y]
    · exact hgt
  rcases hcase with h1 | h1
  · refine ⟨g, s, hg, ?_, h1⟩
    by_contra hg0
    push_neg at hg0
    nlinarith [sq_nonneg s]
  · refine ⟨-g, s, (neg_dvd).2 hg, ?_, by rw [h1]; ring⟩
    by_contra hg0
    push_neg at hg0
    nlinarith [sq_nonneg s]

#print axioms W100_first_descent
