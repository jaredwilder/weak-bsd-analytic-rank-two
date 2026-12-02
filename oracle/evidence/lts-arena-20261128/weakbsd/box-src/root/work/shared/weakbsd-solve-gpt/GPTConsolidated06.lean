import Mathlib
/-! Parity amplifies a possible rank mismatch into at least quadrupling of Sha layers. -/
namespace GPTConsolidatedParity

theorem sha_step_ge_four {r a D S T : ℕ} (hD : 0 < D) (hra : r+2 ≤ a)
    (h : (2^r * D)*T = 2^a*(D*S)) : 4*S ≤ T := by
  have hp : 2^(r+2) ≤ 2^a := Nat.pow_le_pow_right (by decide) hra
  have hc := Nat.mul_le_mul_right (D*S) hp
  rw [pow_add, show (2:ℕ)^2 = 4 by decide] at hc
  rw [← h] at hc
  have he : (2^r * 4)*(D*S) = (2^r * D)*(4*S) := by ring
  rw [he] at hc
  exact Nat.le_of_mul_le_mul_left hc (Nat.mul_pos (by positivity) hD)

theorem sha_growth_lower_four {r a N : ℕ} (D S : ℕ → ℕ)
    (hra : r+2 ≤ a) (hpos : ∀ n ≥ N, 0 < D n ∧ 0 < S n)
    (hD : ∀ n ≥ N, D (n+1) = 2^r * D n)
    (hDS : ∀ n ≥ N, D (n+1)*S (n+1) = 2^a*(D n*S n)) :
    ∀ k : ℕ, 4^k ≤ S (N+k) := by
  intro k
  induction k with
  | zero => simpa using Nat.succ_le_of_lt (hpos N le_rfl).2
  | succ k ih =>
    have hn : N ≤ N+k := by omega
    have hh := hDS (N+k) hn
    rw [hD (N+k) hn] at hh
    have hk := sha_step_ge_four (hpos (N+k) hn).1 hra hh
    simpa [pow_succ, Nat.add_assoc, Nat.mul_comm] using
      (Nat.mul_le_mul_left 4 ih).trans hk

theorem rank_eq_from_parity_growth {r a N : ℕ} (D S : ℕ → ℕ)
    (hr : r ≤ a) (hp : r%2 = a%2)
    (hpos : ∀ n ≥ N, 0 < D n ∧ 0 < S n)
    (hD : ∀ n ≥ N, D (n+1) = 2^r * D n)
    (hDS : ∀ n ≥ N, D (n+1)*S (n+1) = 2^a*(D n*S n))
    (hsmall : ∃ k : ℕ, S (N+k) < 4^k) : r = a := by
  by_contra hn
  have hra : r+2 ≤ a := by omega
  obtain ⟨k,hk⟩ := hsmall
  exact (not_lt_of_ge (sha_growth_lower_four D S hra hpos hD hDS k)) hk

theorem one_dimensional_growth_passes (N : ℕ) :
    ∃ k : ℕ, 2^(N+k) < 4^k := by
  refine ⟨N+1, ?_⟩
  rw [show (4:ℕ)=2^2 by decide, ← pow_mul]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem two_dimensional_growth_fails (N k : ℕ) :
    ¬ 4^(N+k) < 4^k := by
  exact not_lt_of_ge (Nat.pow_le_pow_right (by decide) (by omega))

theorem bounded_growth_passes (S : ℕ → ℕ) (B N : ℕ)
    (hB : ∀ n ≥ N, S n ≤ B) :
    ∃ k : ℕ, S (N+k) < 4^k := by
  exact ⟨B, (hB _ (by omega)).trans_lt (Nat.lt_pow_self (by decide))⟩

#print axioms sha_step_ge_four
#print axioms sha_growth_lower_four
#print axioms rank_eq_from_parity_growth
#print axioms one_dimensional_growth_passes
#print axioms two_dimensional_growth_fails
#print axioms bounded_growth_passes
end GPTConsolidatedParity
