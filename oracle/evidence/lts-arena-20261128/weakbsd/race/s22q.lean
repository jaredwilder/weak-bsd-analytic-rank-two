import FormalConjectures.Millennium.BSD
/-! /solve step 16 (/thinkbigger): the Jacobsthal sum of y² = x³ - x is EVEN for every odd prime p
(so a_p(E32) = -S is even, as a_p = 2a requires). Mod 2 the sum counts x with x³ - x ≠ 0, i.e. p - 3. -/
open Finset

lemma roots_E32 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (univ.filter (fun x : ZMod p => x ^ 3 - x = 0)) = {0, 1, -1} := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  have : x ^ 3 - x = x * (x - 1) * (x + 1) := by ring
  rw [this, mul_eq_zero, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
  exact or_assoc

lemma card_roots_E32 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (univ.filter (fun x : ZMod p => x ^ 3 - x = 0)).card = 3 := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have h1 : (1 : ZMod p) ≠ -1 := (Ring.neg_one_ne_one_of_char_ne_two hch).symm
  rw [roots_E32 p hp2]
  refine Finset.card_eq_three.mpr ⟨0, 1, -1, zero_ne_one, ?_, h1, rfl⟩
  rw [Ne, eq_neg_iff_add_eq_zero, zero_add]; exact one_ne_zero

theorem jacobsthal_even (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    Even (∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - x)) := by
  have key : ∀ c : ZMod p, Even (quadraticChar (ZMod p) c - if c = 0 then 0 else 1) := by
    intro c
    by_cases hc : c = 0
    · subst hc; simp
    · rcases quadraticChar_dichotomy hc with h | h <;> simp [h, hc]
  have hsplit : ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - x)
      = ∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 - x) - if x ^ 3 - x = 0 then 0 else 1)
        + ∑ x : ZMod p, (if x ^ 3 - x = 0 then (0 : ℤ) else 1) := by
    rw [← Finset.sum_add_distrib]; simp
  have hind : ∑ x : ZMod p, (if x ^ 3 - x = 0 then (0 : ℤ) else 1) = (p : ℤ) - 3 := by
    have hc : (univ.filter (fun x : ZMod p => ¬ (x ^ 3 - x = 0))).card = p - 3 := by
      have h : (univ.filter (fun x : ZMod p => x ^ 3 - x = 0)).card
          + (univ.filter (fun x : ZMod p => ¬ (x ^ 3 - x = 0))).card = (univ : Finset (ZMod p)).card := by
        exact Finset.card_filter_add_card_filter_not _
      rw [card_roots_E32 p hp2, card_univ, ZMod.card] at h
      omega
    have hp3 : 3 ≤ p := by
      have := (Fact.out : p.Prime).two_le; omega
    rw [show (∑ x : ZMod p, (if x ^ 3 - x = 0 then (0 : ℤ) else 1))
        = ((univ.filter (fun x : ZMod p => ¬ (x ^ 3 - x = 0))).card : ℤ) by
      rw [Finset.card_filter]; push_cast; refine Finset.sum_congr rfl (fun x _ => ?_); split_ifs <;> simp_all]
    rw [hc]; push_cast [Nat.cast_sub hp3]; ring
  rw [hsplit, hind]
  refine (Finset.even_sum _ (fun x _ => key _)).add ?_
  obtain ⟨k, hk⟩ := (Fact.out : p.Prime).odd_of_ne_two hp2
  exact ⟨k - 1, by rw [hk]; push_cast; ring⟩
