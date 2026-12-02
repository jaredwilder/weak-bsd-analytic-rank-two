
/-- GENERAL self-dual reindex (idea 5): when the level set is closed under m ↦ N/m and the exponents are
self-dual (e(N/m) = e(m)), the complementary eta factors produced by W_N reassemble the SAME eta-quotient.
With etaProd_fricke this makes every self-dual eta-quotient a W_N eigenform (11a, 14a, 15a, 20a, 24a, 27a, 32a,
36a ...). -/
theorem etaProd_selfdual (N : ℕ) (hN : 0 < N) (S : Finset ℕ) (hS : ∀ m ∈ S, 0 < m ∧ m ∣ N)
    (hinv : ∀ m ∈ S, N / m ∈ S) (e : ℕ → ℕ) (he : ∀ m ∈ S, e (N / m) = e m) (z : ℂ) :
    ∏ m ∈ S, η (((N / m : ℕ) : ℂ) * z) ^ e m = ∏ m ∈ S, η ((m : ℂ) * z) ^ e m := by
  apply Finset.prod_nbij' (fun m => N / m) (fun m => N / m)
  · intro m hm; exact hinv m hm
  · intro m hm; exact hinv m hm
  · intro m hm; exact Nat.div_div_self (hS m hm).2 hN.ne'
  · intro m hm; exact Nat.div_div_self (hS m hm).2 hN.ne'
  · intro m hm
    rw [he m hm]

#print axioms etaProd_selfdual
