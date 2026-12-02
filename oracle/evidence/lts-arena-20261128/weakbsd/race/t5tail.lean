
/-! /solve#2 step 5 (/jspace): 8 ∣ Nat.card of Mathlib's point group of y² = x³ - x over any field with 2 ≠ 0 that
contains i with i² = -1. S = ⟨Q⟩ has order 4; T₁ = (1,0) ∉ S has order 2 in E/S. -/

section eight
variable (h2 : (2 : F) ≠ 0) {i : F} (hi : i ^ 2 = -1)

lemma e0 : (0 : F) ^ 3 - 0 = 0 := by ring
lemma e1 : (1 : F) ^ 3 - 1 = 0 := by ring
lemma d0 : 3 * (0 : F) ^ 2 - 1 ≠ 0 := by norm_num
lemma d1 (h2 : (2 : F) ≠ 0) : 3 * (1 : F) ^ 2 - 1 ≠ 0 := by
  intro h; apply h2; linear_combination h

/-- Q has additive order 4. -/
theorem addOrderOf_Q :
    addOrderOf (Point.some i (1 - i) (E32_nonsingular_i h2 hi) : (E32 F).Point) = 4 := by
  have hT0 : (Point.some 0 0 (E32_nonsingular_zero h2) : (E32 F).Point)
      = Point.some 0 0 (E32_nonsingular_root h2 e0 d0) := rfl
  have h2Q : (2 : ℕ) • (Point.some i (1 - i) (E32_nonsingular_i h2 hi) : (E32 F).Point)
      = Point.some 0 0 (E32_nonsingular_zero h2) := by
    rw [two_nsmul, two_Q h2 hi]
  have h4Q : (2 ^ (1 + 1) : ℕ) • (Point.some i (1 - i) (E32_nonsingular_i h2 hi) : (E32 F).Point) = 0 := by
    rw [show (2 ^ (1 + 1) : ℕ) = 2 * 2 by norm_num, mul_nsmul, h2Q, hT0, E32_root_two_torsion h2 e0 d0]
  have hn : ¬ (2 ^ 1 : ℕ) • (Point.some i (1 - i) (E32_nonsingular_i h2 hi) : (E32 F).Point) = 0 := by
    rw [pow_one, h2Q]; exact Point.some_ne_zero _
  have := addOrderOf_eq_prime_pow (p := 2) hn h4Q
  simpa using this

/-- T₁ = (1, 0) is not a multiple of Q. -/
theorem T1_not_mem :
    (Point.some 1 0 (E32_nonsingular_root h2 e1 (d1 h2)) : (E32 F).Point) ∉
      AddSubgroup.zmultiples (Point.some i (1 - i) (E32_nonsingular_i h2 hi) : (E32 F).Point) := by
  set Q : (E32 F).Point := Point.some i (1 - i) (E32_nonsingular_i h2 hi)
  intro hm
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hm
  have hord : addOrderOf Q = 4 := addOrderOf_Q h2 hi
  have hk4 : k • Q = (k % 4) • Q := by
    have := mod_addOrderOf_zsmul Q k; rw [hord] at this; exact this.symm
  have hi1 : i ≠ 1 := by
    intro h; rw [h] at hi; apply h2; linear_combination hi
  rw [hk4] at hk
  have hr : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hr with h | h | h | h <;> rw [h] at hk
  · simp at hk
  · simp only [one_zsmul, Q] at hk
    exact hi1 (Point.some.inj hk).1
  · have : (2 : ℤ) • Q = Point.some 0 0 (E32_nonsingular_zero h2) := by
      rw [show (2 : ℤ) • Q = (2 : ℕ) • Q by norm_cast, two_nsmul, two_Q h2 hi]
    rw [this] at hk
    exact zero_ne_one (Point.some.inj hk).1
  · have : (3 : ℤ) • Q = -Q := by
      have h4 : (4 : ℤ) • Q = 0 := by
        have := addOrderOf_nsmul_eq_zero Q; rw [hord] at this; exact_mod_cast this
      have : (3 : ℤ) • Q = (4 : ℤ) • Q - Q := by rw [sub_eq_add_neg, ← neg_one_zsmul, ← add_zsmul]; norm_num
      rw [this, h4, zero_sub]
    rw [this, Point.neg_some] at hk
    exact hi1 (Point.some.inj hk).1

/-- 8 divides the size of the point group. -/
theorem eight_dvd_card_points (h2 : (2 : F) ≠ 0) {i : F} (hi : i ^ 2 = -1) :
    8 ∣ Nat.card (E32 F).Point := by
  set Q : (E32 F).Point := Point.some i (1 - i) (E32_nonsingular_i h2 hi)
  set S := AddSubgroup.zmultiples Q
  set T : (E32 F).Point := Point.some 1 0 (E32_nonsingular_root h2 e1 (d1 h2))
  have hS : Nat.card S = 4 := by rw [Nat.card_zmultiples, addOrderOf_Q h2 hi]
  have hTq : addOrderOf (QuotientAddGroup.mk T : (E32 F).Point ⧸ S) = 2 := by
    apply addOrderOf_eq_prime
    · rw [two_nsmul, ← QuotientAddGroup.mk_add, ← two_nsmul, E32_root_two_torsion h2 e1 (d1 h2)]; rfl
    · intro h
      exact T1_not_mem h2 hi ((QuotientAddGroup.eq_zero_iff T).mp h)
  have hdq : 2 ∣ Nat.card ((E32 F).Point ⧸ S) := hTq ▸ addOrderOf_dvd_natCard _
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup S, hS]
  obtain ⟨m, hm⟩ := hdq
  exact ⟨m, by rw [hm]; ring⟩
end eight
