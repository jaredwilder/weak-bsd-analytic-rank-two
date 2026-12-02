import Mathlib

open ArithmeticFunction

/-- prime-power growth from a Hecke recursion: |b(p^k)| ≤ (2p)^k. -/
theorem hecke_ppow_le (b : ArithmeticFunction ℤ) (p : ℕ) (hp : p.Prime) (e : ℤ) (he0 : 0 ≤ e) (hep : e ≤ p)
    (h1 : b 1 = 1) (hbp : |b p| ≤ p)
    (hrec : ∀ k, b (p ^ (k + 2)) = b p * b (p ^ (k + 1)) - e * b (p ^ k)) :
    ∀ k, |b (p ^ k)| ≤ (2 * (p : ℤ)) ^ k := by
  have hp1 : (1 : ℤ) ≤ p := by exact_mod_cast hp.one_lt.le
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp [h1]
    | 1 => simp only [pow_one]; nlinarith [abs_nonneg (b p)]
    | k + 2 =>
      rw [hrec k]
      have i1 := ih (k + 1) (by omega)
      have i0 := ih k (by omega)
      have hpos : (0 : ℤ) ≤ (2 * p) ^ k := by positivity
      calc |b p * b (p ^ (k + 1)) - e * b (p ^ k)|
          ≤ |b p| * |b (p ^ (k + 1))| + e * |b (p ^ k)| := by
            refine le_trans (abs_sub _ _) ?_
            rw [abs_mul, abs_mul, abs_of_nonneg he0]
        _ ≤ p * (2 * p) ^ (k + 1) + p * (2 * p) ^ k := by
            gcongr
        _ ≤ (2 * (p : ℤ)) ^ (k + 2) := by
            rw [pow_succ, pow_succ, pow_succ]
            nlinarith [mul_nonneg hpos (by linarith : (0 : ℤ) ≤ p)]

/-- THE COEFFICIENT BOUND the W1 certificate needs, any multiplicative ℤ-sequence with a Hecke recursion at every prime
    (|b p| ≤ p, b(p^{k+2}) = b p · b(p^{k+1}) - e_p · b(p^k), 0 ≤ e_p ≤ p): |b n| ≤ n². Elliptic-curve L-coefficients
    satisfy it (|a_p| ≤ p from 1 ≤ #E(F_p) ≤ 2p+1; e_p = p good, 0 bad). -/
theorem hecke_abs_le_sq (b : ArithmeticFunction ℤ) (hb : b.IsMultiplicative)
    (e : ℕ → ℤ) (he0 : ∀ p, 0 ≤ e p) (hep : ∀ p, e p ≤ p)
    (hbp : ∀ p, p.Prime → |b p| ≤ p)
    (hrec : ∀ p, p.Prime → ∀ k, b (p ^ (k + 2)) = b p * b (p ^ (k + 1)) - e p * b (p ^ k))
    (n : ℕ) : |b n| ≤ (n : ℤ) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hpp : ∀ p k, p.Prime → |b (p ^ k)| ≤ ((p ^ k : ℕ) : ℤ) ^ 2 := by
    intro p k hp
    have h := hecke_ppow_le b p hp (e p) (he0 p) (hep p) hb.map_one (hbp p hp) (hrec p hp) k
    refine le_trans h ?_
    push_cast
    rw [← pow_mul, mul_comm k 2, pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    have : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
    nlinarith
  rw [hb.multiplicative_factorization b hn.ne']
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn.ne']
  rw [Nat.cast_finsuppProd, Finsupp.prod, Finsupp.prod, ← Finset.prod_pow]
  refine le_trans (Finset.abs_prod _ _).le ?_
  refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun p hp => ?_)
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using hp)
  simpa using hpp p (n.factorization p) hpr

#print axioms hecke_abs_le_sq
