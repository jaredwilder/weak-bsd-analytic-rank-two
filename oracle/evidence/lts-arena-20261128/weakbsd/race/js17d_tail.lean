
/-- GENERAL W_N eigen-law for every self-dual eta-quotient: g(-1/(Nz)) = (explicit weight factor) * g(z). -/
theorem etaProd_W_eigen (N : ℕ) (hN : 0 < N) (S : Finset ℕ) (hS : ∀ m ∈ S, 0 < m ∧ m ∣ N)
    (hinv : ∀ m ∈ S, N / m ∈ S) (e : ℕ → ℕ) (he : ∀ m ∈ S, e (N / m) = e m) (z : ℂ) (hz : 0 < z.im) :
    ∏ m ∈ S, η (m * (-1 / (N * z))) ^ e m =
      (∏ m ∈ S, ((sqrt I)⁻¹ * sqrt (((N / m : ℕ) : ℂ) * z)) ^ e m) * ∏ m ∈ S, η ((m : ℂ) * z) ^ e m := by
  rw [etaProd_fricke N hN S hS e z hz, ← etaProd_selfdual N hN S hS hinv e he z, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun m _ => ?_)
  rw [← mul_pow, mul_assoc]

#print axioms etaProd_W_eigen
