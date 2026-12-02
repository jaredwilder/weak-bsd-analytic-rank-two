import FormalConjectures.Millennium.BSD
/-! sign of a_p(E32), arithmetic half: if p = a² + b² (a odd, b even, a + b ≡ 1 mod 4) and c = ±2a with
c ≡ p + 1 (mod 8)  [which is 8 ∣ #E = p + 1 - c], then c = 2a. So 8 ∣ #E(F_p) is exactly the missing sign. -/

lemma key8 : ∀ x y : ZMod 8, (x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 7) → (y = 0 ∨ y = 2 ∨ y = 4 ∨ y = 6) →
    (x + y = 1 ∨ x + y = 5) → -2 * x - (x ^ 2 + y ^ 2 + 1) ≠ 0 := by decide

lemma zmod8_cases (a : ℤ) : (a : ZMod 8) = ((a % 8 : ℤ) : ZMod 8) := by
  have h := ZMod.intCast_mod a 8
  push_cast at h
  exact h.symm

theorem sign_from_mod8 (a b c : ℤ) (ha : a % 2 = 1) (hb : b % 2 = 0) (hab : (a + b) % 4 = 1)
    (hc : c = 2 * a ∨ c = -2 * a) (h8 : (8 : ℤ) ∣ c - (a ^ 2 + b ^ 2 + 1)) : c = 2 * a := by
  rcases hc with h | h
  · exact h
  · exfalso
    subst h
    have hz : ((-2 * a - (a ^ 2 + b ^ 2 + 1) : ℤ) : ZMod 8) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr h8
    push_cast at hz
    have hx : (a : ZMod 8) = 1 ∨ (a : ZMod 8) = 3 ∨ (a : ZMod 8) = 5 ∨ (a : ZMod 8) = 7 := by
      rw [zmod8_cases a]
      have : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
      rcases this with h | h | h | h <;> rw [h] <;> decide
    have hy : (b : ZMod 8) = 0 ∨ (b : ZMod 8) = 2 ∨ (b : ZMod 8) = 4 ∨ (b : ZMod 8) = 6 := by
      rw [zmod8_cases b]
      have : b % 8 = 0 ∨ b % 8 = 2 ∨ b % 8 = 4 ∨ b % 8 = 6 := by omega
      rcases this with h | h | h | h <;> rw [h] <;> decide
    have hs : (a : ZMod 8) + (b : ZMod 8) = 1 ∨ (a : ZMod 8) + (b : ZMod 8) = 5 := by
      rw [← Int.cast_add, zmod8_cases (a + b)]
      have : (a + b) % 8 = 1 ∨ (a + b) % 8 = 5 := by omega
      rcases this with h | h <;> rw [h] <;> decide
    exact key8 _ _ hx hy hs hz
