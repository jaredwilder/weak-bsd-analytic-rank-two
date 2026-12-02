
/-- **Pairwise non-isogeny of the prime family**: for distinct primes n, m ≡ 5 mod 8, the congruent curves
y² = x³ - n²x and y² = x³ - m²x have different L-functions (so are not isogenous). Routes the open
dirichlet_separate through the CLEAN family-restricted dirichlet_separate_primes. -/
theorem En_family_pairwise_distinct (n m : ℕ) (hn : n.Prime ∧ n % 8 = 5) (hm : m.Prime ∧ m % 8 = 5)
    (hne : n ≠ m) : (EnQ (n : ℤ)).LFunction ≠ (EnQ (m : ℤ)).LFunction :=
  En_LFunction_distinct (n : ℤ) (m : ℤ)
    (triangle_sep_of (n : ℤ) (m : ℤ) E32_ap_ne_zero_one_mod_four_clean
      (dirichlet_separate_primes n m hn.1 hm.1 (by omega) (by omega) hne))

/-- **The infinite family**: infinitely many primes n ≡ 5 mod 8, and their congruent curves have pairwise
distinct L-functions (pairwise non-isogenous). -/
theorem En_family_infinite_nonisogenous :
    {p : ℕ | p.Prime ∧ p % 8 = 5}.Infinite ∧
      ∀ n ∈ {p : ℕ | p.Prime ∧ p % 8 = 5}, ∀ m ∈ {p : ℕ | p.Prime ∧ p % 8 = 5}, n ≠ m →
        (EnQ (n : ℤ)).LFunction ≠ (EnQ (m : ℤ)).LFunction :=
  ⟨infinite_primes_five_mod_eight, fun n hn m hm hne => En_family_pairwise_distinct n m hn hm hne⟩

#print axioms En_family_pairwise_distinct
#print axioms En_family_infinite_nonisogenous
