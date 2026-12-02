import Mathlib
/-! COWBOY R3 (GAP B2.3, δ_image second coordinate): the generic square-class engine, and its use for
x − n: if (m−ne)·(m(m+ne)) = W², m, e coprime, then m − ne = ± g·s² with g ∣ 2n². -/

theorem square_class_of_mul (u V W K : ℤ) (hu : u ≠ 0) (h : W ^ 2 = u * V)
    (hdiv : ∀ g : ℤ, g ∣ u → g ∣ V → g ∣ K) :
    ∃ g s : ℤ, g ∣ K ∧ (u = g * s ^ 2 ∨ u = -(g * s ^ 2)) := by
  have hpos : 0 < Int.gcd u V := Int.gcd_pos_of_ne_zero_left V hu
  obtain ⟨g, m1, R1, hg, hgcd, hm1, hR1⟩ := Int.exists_gcd_one' hpos
  have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have hgu : (g : ℤ) ∣ u := ⟨m1, by rw [hm1]; ring⟩
  have hgV : (g : ℤ) ∣ V := ⟨R1, by rw [hR1]; ring⟩
  have hgK := hdiv g hgu hgV
  have hW : W ^ 2 = (g : ℤ) ^ 2 * (m1 * R1) := by rw [h, hm1, hR1]; ring
  have hgW : (g : ℤ) ∣ W := (Int.pow_dvd_pow_iff two_ne_zero).1 ⟨m1 * R1, hW⟩
  obtain ⟨w, hw⟩ := hgW
  have hmR : m1 * R1 = w ^ 2 := by
    have : (g : ℤ) ^ 2 * (m1 * R1) = (g : ℤ) ^ 2 * w ^ 2 := by rw [← hW, hw]; ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hg0) this
  obtain ⟨s, hs | hs⟩ := Int.sq_of_gcd_eq_one hgcd hmR
  · exact ⟨g, s, hgK, Or.inl (by rw [hm1, hs]; ring)⟩
  · exact ⟨g, s, hgK, Or.inr (by rw [hm1, hs]; ring)⟩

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
