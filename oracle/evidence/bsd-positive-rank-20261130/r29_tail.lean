
/-- /solve#2 step 4: THE COEFFICIENT TWIST, COMPOSED. Multiplicative a, b with b(p^k) given at bad primes as
χ(p)^k a(p^k), and at good primes both obeying the Hecke recursion with traces a_p and χ(p) a_p (χ(p)² = 1):
then b = χ · a everywhere. Feeds the E_n = twist-of-32a coefficient match from point counts. -/
theorem twist_of_hecke {R : Type*} [CommRing R] {a b : ArithmeticFunction R} (χ : ℕ →* R)
    (ha : a.IsMultiplicative) (hb : b.IsMultiplicative) (good : ℕ → Prop) (q : ℕ → R)
    (hsq : ∀ p, p.Prime → good p → χ p * χ p = 1)
    (hag : ∀ p k, p.Prime → good p → a (p ^ (k + 2)) = a p * a (p ^ (k + 1)) - q p * a (p ^ k))
    (hbg : ∀ p k, p.Prime → good p → b (p ^ (k + 2)) = b p * b (p ^ (k + 1)) - q p * b (p ^ k))
    (hp1 : ∀ p, p.Prime → good p → b p = χ p * a p)
    (hbad : ∀ p k, p.Prime → ¬ good p → b (p ^ k) = χ p ^ k * a (p ^ k))
    (n : ℕ) (hn : n ≠ 0) : b n = χ n * a n := by
  refine twist_of_prime_powers χ ha hb (fun p k hp => ?_) n hn
  by_cases hg : good p
  · have := hecke_twist (a p) (q p) (χ p) (hsq p hp hg) (fun k => a (p ^ k)) (fun k => b (p ^ k))
      (by simp [ha.map_one]) (by simp) (fun k => hag p k hp hg)
      (by simp [hb.map_one]) (by simp [hp1 p hp hg]) (fun k => by rw [hbg p k hp hg, hp1 p hp hg]) k
    exact this
  · exact hbad p k hp hg
