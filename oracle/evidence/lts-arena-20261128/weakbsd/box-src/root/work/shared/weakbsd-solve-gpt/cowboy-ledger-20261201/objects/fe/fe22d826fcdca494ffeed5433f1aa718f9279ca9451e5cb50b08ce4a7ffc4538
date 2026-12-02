import Mathlib
/-! Exact finite-group leaf and quantitative bound on compatible 2-division towers. -/
namespace GPTConsolidatedFinite

theorem finite_no_infinite_two_divisible (A : Type) [AddCommGroup A] [Finite A]
    (x : A) (hx : (2:ℕ) • x = 0)
    (hd : ∀ j : ℕ, ∃ y : A, (2^j : ℕ) • y = x) : x = 0 := by
  let j := Nat.card A
  obtain ⟨y,hy⟩ := hd j
  have hz : (2^(j+1):ℕ) • y = 0 := by
    rw [pow_succ', mul_smul, hy, hx]
  have hdiv : addOrderOf y ∣ 2^(j+1) :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz
  obtain ⟨k,hk,hord⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdiv
  have hc : addOrderOf y ≤ j := Nat.le_of_dvd Nat.card_pos (addOrderOf_dvd_natCard y)
  have hk' : k ≤ j := by
    rw [hord] at hc
    have := Nat.lt_pow_self (n := k) (by decide : 1 < 2)
    omega
  have hd' : addOrderOf y ∣ 2^j := by
    rw [hord]
    exact pow_dvd_pow _ hk'
  rw [← hy]
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp hd'

theorem tower_layer_order (A : Type) [AddCommGroup A] (x : ℕ → A)
    (h0 : x 0 ≠ 0) (h2 : (2:ℕ) • x 0 = 0)
    (ht : ∀ n, (2:ℕ) • x (n+1) = x n) :
    ∀ n, addOrderOf (x n) = 2^(n+1) := by
  intro n
  have hpow : (2^n : ℕ) • x n = x 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_smul, ht, ih]
  have hz : (2^(n+1):ℕ) • x n = 0 := by
    rw [pow_succ', mul_smul, hpow, h2]
  obtain ⟨k,hk,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz)
  have hnot : ¬ k ≤ n := by
    intro hk'
    have hdiv : addOrderOf (x n) ∣ 2^n := by
      rw [he]; exact pow_dvd_pow _ hk'
    exact h0 (hpow.symm.trans (addOrderOf_dvd_iff_nsmul_eq_zero.mp hdiv))
  have hk'' : k = n+1 := by omega
  simpa [hk''] using he

#print axioms finite_no_infinite_two_divisible
#print axioms tower_layer_order
end GPTConsolidatedFinite
