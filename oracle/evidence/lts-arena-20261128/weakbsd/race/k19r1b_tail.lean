
/-- GENERAL kernel FE for EVERY self-dual even eta-quotient (the pair_of_scaled_kernel input for each
eta-quotient curve: 11a, 14a, 15a, 20a, 24a, 27a, 32a, 36a): with F(t) = ∏ η(m·it)^{2a(m)},
F(1/(N t)) = (∏ ((N/m) t)^{a(m)}) · F(t) for t > 0. -/
theorem etaProd_kernel_FE (N : ℕ) (hN : 0 < N) (S : Finset ℕ) (hS : ∀ m ∈ S, 0 < m ∧ m ∣ N)
    (hinv : ∀ m ∈ S, N / m ∈ S) (a : ℕ → ℕ) (ha : ∀ m ∈ S, a (N / m) = a m) (t : ℝ) (ht : 0 < t) :
    ∏ m ∈ S, η ((m : ℂ) * (I * ((1 / (N * t) : ℝ) : ℂ))) ^ (2 * a m) =
      (∏ m ∈ S, (((N / m : ℕ) : ℂ) * t) ^ a m) * ∏ m ∈ S, η ((m : ℂ) * (I * t)) ^ (2 * a m) := by
  have hz : 0 < (I * (t : ℂ)).im := by simpa using ht
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have key : I * (((1 / (N * t) : ℝ)) : ℂ) = -1 / ((N : ℂ) * (I * t)) := by
    push_cast
    field_simp
    ring_nf
    simp [Complex.I_sq]
  rw [key, etaProd_W_even N hN S hS hinv a ha (I * t) hz]
  congr 1
  refine Finset.prod_congr rfl (fun m _ => ?_)
  congr 1
  rw [show -I * (((N / m : ℕ) : ℂ) * (I * t)) = ((N / m : ℕ) : ℂ) * t * -(I * I) by ring, Complex.I_mul_I]
  ring

#print axioms etaProd_kernel_FE
