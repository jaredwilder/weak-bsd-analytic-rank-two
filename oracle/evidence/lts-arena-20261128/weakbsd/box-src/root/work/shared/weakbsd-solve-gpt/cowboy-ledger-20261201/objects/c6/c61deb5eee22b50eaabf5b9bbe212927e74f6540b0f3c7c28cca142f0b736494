import Mathlib
/-! COWBOY R2 (GAP B2.3, δ_image core): if m·(m−ne)(m+ne) = W² with m, e coprime, m ≠ 0, then
m = ± g·s² with g ∣ n². So the square class of x = m/a² lies among ± divisors of n² (every n). -/

theorem num_class (m n e W : ℤ) (hm : m ≠ 0) (hco : IsCoprime m e)
    (h : W ^ 2 = m * ((m - n * e) * (m + n * e))) :
    ∃ g s : ℤ, g ∣ n ^ 2 ∧ (m = g * s ^ 2 ∨ m = -(g * s ^ 2)) := by
  set R := (m - n * e) * (m + n * e) with hR
  have hpos : 0 < Int.gcd m R := Int.gcd_pos_of_ne_zero_left R hm
  obtain ⟨g, m1, R1, hg, hgcd, hm1, hR1⟩ := Int.exists_gcd_one' hpos
  have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  -- g ∣ n²
  have hgm : (g : ℤ) ∣ m := ⟨m1, by rw [hm1]; ring⟩
  have hgR : (g : ℤ) ∣ R := ⟨R1, by rw [hR1]; ring⟩
  have hge : IsCoprime (g : ℤ) e := by
    obtain ⟨k, hk⟩ := hgm
    rw [hk] at hco; exact hco.of_mul_left_left
  have hgdiv : (g : ℤ) ∣ n ^ 2 * e ^ 2 := by
    have : n ^ 2 * e ^ 2 = m * m - R := by rw [hR]; ring
    rw [this]; exact dvd_sub (dvd_mul_of_dvd_left hgm m) hgR
  have hgn : (g : ℤ) ∣ n ^ 2 := (hge.pow_right (n := 2)).dvd_of_dvd_mul_right hgdiv
  -- m1 · R1 is a square
  have hW : W ^ 2 = (g : ℤ) ^ 2 * (m1 * R1) := by rw [h, hm1, hR1]; ring
  have hgW : (g : ℤ) ∣ W := by
    have : (g : ℤ) ^ 2 ∣ W ^ 2 := ⟨m1 * R1, hW⟩
    exact (Int.pow_dvd_pow_iff two_ne_zero).1 this
  obtain ⟨w, hw⟩ := hgW
  have hmR : m1 * R1 = w ^ 2 := by
    have : (g : ℤ) ^ 2 * (m1 * R1) = (g : ℤ) ^ 2 * w ^ 2 := by rw [← hW, hw]; ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hg0) this
  obtain ⟨s, hs | hs⟩ := Int.sq_of_gcd_eq_one hgcd hmR
  · exact ⟨g, s, hgn, Or.inl (by rw [hm1, hs]; ring)⟩
  · exact ⟨g, s, hgn, Or.inr (by rw [hm1, hs]; ring)⟩

#print axioms num_class
