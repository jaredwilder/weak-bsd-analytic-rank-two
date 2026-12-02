import FormalConjectures.Millennium.BSD
import Mathlib
/-! Remove eventual stabilization from the descent route; a strict dyadic growth test suffices. -/
namespace GPTConsolidated
theorem sha_step_ge_two {r a D S T : ℕ} (hD : 0 < D) (hra : r < a)
    (h : (2^r * D)*T = 2^a*(D*S)) : 2*S ≤ T := by
  have hp : 2^(r+1) ≤ 2^a := Nat.pow_le_pow_right (by decide) (by omega)
  have hc := Nat.mul_le_mul_right (D*S) hp
  rw [pow_succ] at hc
  rw [← h] at hc
  have he : (2^r * 2)*(D*S) = (2^r * D)*(2*S) := by ring
  rw [he] at hc
  exact Nat.le_of_mul_le_mul_left hc (Nat.mul_pos (by positivity) hD)

theorem sha_growth_lower {r a N : ℕ} (D S : ℕ → ℕ)
    (hra : r < a) (hpos : ∀ n ≥ N, 0 < D n ∧ 0 < S n)
    (hD : ∀ n ≥ N, D (n+1) = 2^r * D n)
    (hDS : ∀ n ≥ N, D (n+1)*S (n+1) = 2^a*(D n*S n)) :
    ∀ k : ℕ, 2^k ≤ S (N+k) := by
  intro k
  induction k with
  | zero => simpa using Nat.succ_le_of_lt (hpos N le_rfl).2
  | succ k ih =>
    have hn : N ≤ N+k := by omega
    have hh := hDS (N+k) hn
    rw [hD (N+k) hn] at hh
    have hk := sha_step_ge_two (hpos (N+k) hn).1 hra hh
    simpa [pow_succ, Nat.add_assoc, Nat.mul_comm] using
      (Nat.mul_le_mul_left 2 ih).trans hk

theorem rank_le_of_monotone_growth {r a D S T : ℕ}
    (hD : 0 < D) (hS : 0 < S) (hST : S ≤ T)
    (h : (2^r * D)*T = 2^a*(D*S)) : r ≤ a := by
  by_contra hn
  have hp : 2^a < 2^r := Nat.pow_lt_pow_right (by decide) (by omega)
  have hc : 2^a*(D*S) < 2^r*(D*S) :=
    Nat.mul_lt_mul_of_pos_right hp (Nat.mul_pos hD hS)
  have hb : 2^r*(D*S) ≤ (2^r*D)*T := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hST
  omega

theorem rank_eq_of_shifted_dyadic_test {r a N : ℕ} (D S : ℕ → ℕ)
    (hpos : ∀ n ≥ N, 0 < D n ∧ 0 < S n)
    (hD : ∀ n ≥ N, D (n+1) = 2^r * D n)
    (hDS : ∀ n ≥ N, D (n+1)*S (n+1) = 2^a*(D n*S n))
    (hmono : S N ≤ S (N+1))
    (hsmall : ∃ k : ℕ, S (N+k) < 2^k) : r = a := by
  have hh := hDS N le_rfl
  rw [hD N le_rfl] at hh
  have hle := rank_le_of_monotone_growth (hpos N le_rfl).1
    (hpos N le_rfl).2 hmono hh
  apply le_antisymm hle
  by_contra hn
  have hra : r < a := by omega
  obtain ⟨k,hk⟩ := hsmall
  exact (not_lt_of_ge (sha_growth_lower D S hra hpos hD hDS k)) hk

theorem dyadic_test_of_bounded {S : ℕ → ℕ} (B N : ℕ)
    (hB : ∀ n ≥ N, S n ≤ B) :
    ∃ k : ℕ, S (N+k) < 2^k := by
  exact ⟨B, (hB _ (by omega)).trans_lt (Nat.lt_pow_self (by decide))⟩

#print axioms sha_step_ge_two
#print axioms sha_growth_lower
#print axioms rank_le_of_monotone_growth
#print axioms rank_eq_of_shifted_dyadic_test
#print axioms dyadic_test_of_bounded
end GPTConsolidated
