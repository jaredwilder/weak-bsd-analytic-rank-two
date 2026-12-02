import Mathlib

/-! /solve run 4 step 9 (/jspace): UNIQUENESS of p = a² + b² (Fermat). Not in Mathlib at the arena pin
(probe s4p9). Elementary route, no ℤ[i]: Brahmagupta + p | (ac+bd)(ac-bd). Race agent's blocker (iii). -/

/-- If p is prime, p ∣ x and x² + y² = p², then x = 0 or y = 0. -/
lemma sq_sum_eq_sq_prime {p : ℕ} (hp : p.Prime) {x y : ℤ} (hx : (p : ℤ) ∣ x)
    (h : x ^ 2 + y ^ 2 = (p : ℤ) ^ 2) : x = 0 ∨ y = 0 := by
  obtain ⟨u, rfl⟩ := hx
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hy2 : (p : ℤ) ^ 2 ∣ y ^ 2 := ⟨1 - u ^ 2, by linear_combination h⟩
  have hy : (p : ℤ) ∣ y := (Int.pow_dvd_pow_iff two_ne_zero).1 hy2
  obtain ⟨v, rfl⟩ := hy
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h1 : u ^ 2 + v ^ 2 = 1 := by
    have : (p : ℤ) ^ 2 * (u ^ 2 + v ^ 2 - 1) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 h0) hp0
    · linarith
  have : u = 0 ∨ v = 0 := by
    have hu : u ^ 2 ≤ 1 := by nlinarith [sq_nonneg v]
    have hv : v ^ 2 ≤ 1 := by nlinarith [sq_nonneg u]
    have hu' : -1 ≤ u ∧ u ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    have hv' : -1 ≤ v ∧ v ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    rcases hu' with ⟨hu1, hu2⟩
    rcases hv' with ⟨hv1, hv2⟩
    interval_cases u <;> interval_cases v <;> simp_all
  rcases this with rfl | rfl <;> simp

/-- Core: if a²+b² = c²+d² = p (prime) and p ∣ ac+bd then the representations agree up to order/sign. -/
lemma two_sq_core {p : ℕ} (hp : p.Prime) {a b c d : ℤ} (h1 : a ^ 2 + b ^ 2 = p)
    (h2 : c ^ 2 + d ^ 2 = p) (hdiv : (p : ℤ) ∣ a * c + b * d) :
    (a ^ 2 = c ^ 2 ∧ b ^ 2 = d ^ 2) ∨ (a ^ 2 = d ^ 2 ∧ b ^ 2 = c ^ 2) := by
  have hbr : (a * c + b * d) ^ 2 + (a * d - b * c) ^ 2 = (p : ℤ) ^ 2 := by
    rw [sq (p : ℤ)]; nth_rewrite 1 [← h1]; rw [← h2]; ring
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  rcases sq_sum_eq_sq_prime hp hdiv hbr with h0 | h0
  · right
    have hac : a * c = -(b * d) := by linarith
    constructor
    · have : a ^ 2 * (p : ℤ) = d ^ 2 * p := by
        have e : (a * c) ^ 2 = (b * d) ^ 2 := by rw [hac]; ring
        nth_rewrite 1 [← h2]; rw [← h1]; linear_combination e
      exact mul_right_cancel₀ hp0.ne' this
    · have : b ^ 2 * (p : ℤ) = c ^ 2 * p := by
        have e : (a * c) ^ 2 = (b * d) ^ 2 := by rw [hac]; ring
        nth_rewrite 1 [← h2]; rw [← h1]; linear_combination (-1 : ℤ) * e
      exact mul_right_cancel₀ hp0.ne' this
  · left
    have had : a * d = b * c := by linarith
    constructor
    · have : a ^ 2 * (p : ℤ) = c ^ 2 * p := by
        have e : (a * d) ^ 2 = (b * c) ^ 2 := by rw [had]
        nth_rewrite 1 [← h2]; rw [← h1]; linear_combination e
      exact mul_right_cancel₀ hp0.ne' this
    · have : b ^ 2 * (p : ℤ) = d ^ 2 * p := by
        have e : (a * d) ^ 2 = (b * c) ^ 2 := by rw [had]
        nth_rewrite 1 [← h2]; rw [← h1]; linear_combination (-1 : ℤ) * e
      exact mul_right_cancel₀ hp0.ne' this

/-- **Uniqueness of the two-square representation of a prime.** -/
theorem prime_two_sq_unique {p : ℕ} (hp : p.Prime) {a b c d : ℤ} (h1 : a ^ 2 + b ^ 2 = p)
    (h2 : c ^ 2 + d ^ 2 = p) :
    (a ^ 2 = c ^ 2 ∧ b ^ 2 = d ^ 2) ∨ (a ^ 2 = d ^ 2 ∧ b ^ 2 = c ^ 2) := by
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hprod : (p : ℤ) ∣ (a * c + b * d) * (a * c - b * d) :=
    ⟨c ^ 2 - b ^ 2, by linear_combination (c ^ 2) * h1 - b ^ 2 * h2 - (a ^ 2 + b ^ 2) * 0 + 0 * h1 +
      (b ^ 2) * h2 - (b ^ 2) * h2 + 0⟩
  rcases hpp.dvd_or_dvd hprod with h | h
  · exact two_sq_core hp h1 h2 h
  · have h2' : c ^ 2 + (-d) ^ 2 = p := by rw [neg_sq]; exact h2
    have hdv : (p : ℤ) ∣ a * c + b * -d := by
      have e : a * c + b * -d = a * c - b * d := by ring
      rw [e]; exact h
    have := two_sq_core hp h1 h2' hdv
    simpa [neg_sq] using this
