import Mathlib
open ArithmeticFunction

/-! /solve#2 step 2: W2(b) GENERAL. A twist of a multiplicative coefficient sequence is decided on prime
powers: if b(p^k) = χ(p)^k · a(p^k) for every prime power, then b(n) = χ(n) · a(n) for every n. With
twist_charsum (a_p level) and the Hecke recursion this gives the full L-series coefficient match for every E_n. -/

theorem twist_of_prime_powers {R : Type*} [CommRing R] {a b : ArithmeticFunction R} (χ : ℕ →* R)
    (ha : a.IsMultiplicative) (hb : b.IsMultiplicative)
    (hpp : ∀ p k : ℕ, p.Prime → b (p ^ k) = χ p ^ k * a (p ^ k)) (n : ℕ) (hn : n ≠ 0) :
    b n = χ n * a n := by
  set c : ArithmeticFunction R := ⟨fun m => if m = 0 then 0 else χ m * a m, by simp⟩ with hc
  have hcm : c.IsMultiplicative := by
    refine ⟨by simp [c, ha.map_one], fun {m n} hmn => ?_⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [c]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [c]
    simp [c, Nat.mul_ne_zero hm.ne' hn.ne', hm.ne', hn.ne', ha.map_mul_of_coprime hmn]
    ring
  have heq : b = c := by
    rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers b hb c hcm]
    intro p k hp
    simp only [c, coe_mk, pow_ne_zero k hp.ne_zero, if_false, map_pow]
    exact hpp p k hp
  rw [heq]
  simp [c, hn]
