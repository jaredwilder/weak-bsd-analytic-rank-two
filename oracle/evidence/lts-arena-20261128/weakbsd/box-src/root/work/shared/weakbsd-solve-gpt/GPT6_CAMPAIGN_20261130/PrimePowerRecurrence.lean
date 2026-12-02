import Mathlib
/-! An actual induction turning local Hecke/Euler second-order recurrences
into exact agreement at every prime power. -/
namespace GPT6CampaignRecurrence

theorem local_second_order_uniqueness
    (a b : ℕ → ℂ) (Q : ℕ → ℂ)
    (h0 : a 1 = b 1)
    (h1 : ∀ p : ℕ, p.Prime → a p = b p)
    (ha : ∀ p k : ℕ, p.Prime →
      a (p^(k+2)) = a p * a (p^(k+1)) - Q p * a (p^k))
    (hb : ∀ p k : ℕ, p.Prime →
      b (p^(k+2)) = b p * b (p^(k+1)) - Q p * b (p^k)) :
    ∀ p k : ℕ, p.Prime → a (p^k) = b (p^k) := by
  intro p k hp
  induction k using Nat.twoStepInduction with
  | zero =>
    simpa only [pow_zero] using h0
  | one =>
    simpa only [pow_one] using h1 p hp
  | more k hk0 hk1 =>
    rw [ha p k hp, hb p k hp, h1 p hp, hk1, hk0]

theorem local_first_order_uniqueness
    (a b : ℕ → ℂ)
    (h0 : a 1 = b 1)
    (h1 : ∀ p : ℕ, p.Prime → a p = b p)
    (ha : ∀ p k : ℕ, p.Prime →
      a (p^(k+1)) = a p * a (p^k))
    (hb : ∀ p k : ℕ, p.Prime →
      b (p^(k+1)) = b p * b (p^k)) :
    ∀ p k : ℕ, p.Prime → a (p^k) = b (p^k) := by
  intro p k hp
  induction k with
  | zero =>
    simpa only [pow_zero] using h0
  | succ k ih =>
    rw [ha p k hp, hb p k hp, h1 p hp, ih]

theorem local_mixed_order_uniqueness
    (a b : ℕ → ℂ) (Q : ℕ → ℂ)
    (good : ℕ → Prop)
    (h0 : a 1 = b 1)
    (h1 : ∀ p : ℕ, p.Prime → a p = b p)
    (ha_good : ∀ p k : ℕ, p.Prime → good p →
      a (p^(k+2)) = a p * a (p^(k+1)) - Q p * a (p^k))
    (hb_good : ∀ p k : ℕ, p.Prime → good p →
      b (p^(k+2)) = b p * b (p^(k+1)) - Q p * b (p^k))
    (ha_bad : ∀ p k : ℕ, p.Prime → ¬ good p →
      a (p^(k+1)) = a p * a (p^k))
    (hb_bad : ∀ p k : ℕ, p.Prime → ¬ good p →
      b (p^(k+1)) = b p * b (p^k)) :
    ∀ p k : ℕ, p.Prime → a (p^k) = b (p^k) := by
  intro p k hp
  by_cases hg : good p
  · induction k using Nat.twoStepInduction with
    | zero => simpa only [pow_zero] using h0
    | one => simpa only [pow_one] using h1 p hp
    | more k hk0 hk1 =>
      rw [ha_good p k hp hg, hb_good p k hp hg, h1 p hp, hk1, hk0]
  · induction k with
    | zero => simpa only [pow_zero] using h0
    | succ k ih =>
      rw [ha_bad p k hp hg, hb_bad p k hp hg, h1 p hp, ih]

#print axioms local_second_order_uniqueness
#print axioms local_first_order_uniqueness
#print axioms local_mixed_order_uniqueness
end GPT6CampaignRecurrence
