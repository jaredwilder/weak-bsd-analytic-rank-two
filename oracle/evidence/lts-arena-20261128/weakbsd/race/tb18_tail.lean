
/-- GENERAL closed-form W_N law for every self-dual eta-quotient with EVEN exponents e = 2a (all weight-k
newforms of the classical eta-quotient curves): g(-1/(Nz)) = ∏ (-i (N/m) z)^{a m} · g(z). No square roots left.
32a: a = 1 at 4, 8 gives (-8iz)(-4iz) = -32 z². -/
theorem etaProd_W_even (N : ℕ) (hN : 0 < N) (S : Finset ℕ) (hS : ∀ m ∈ S, 0 < m ∧ m ∣ N)
    (hinv : ∀ m ∈ S, N / m ∈ S) (a : ℕ → ℕ) (ha : ∀ m ∈ S, a (N / m) = a m) (z : ℂ) (hz : 0 < z.im) :
    ∏ m ∈ S, η (m * (-1 / (N * z))) ^ (2 * a m) =
      (∏ m ∈ S, (-I * (((N / m : ℕ) : ℂ) * z)) ^ a m) * ∏ m ∈ S, η ((m : ℂ) * z) ^ (2 * a m) := by
  rw [etaProd_W_eigen N hN S hS hinv (fun m => 2 * a m) (fun m hm => by simp only [ha m hm]) z hz]
  congr 1
  refine Finset.prod_congr rfl (fun m hm => ?_)
  obtain ⟨hm0, hmN⟩ := hS m hm
  have hd0 : 0 < N / m := Nat.div_pos (Nat.le_of_dvd hN hmN) hm0
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hw : ((N / m : ℕ) : ℂ) * z ≠ 0 := mul_ne_zero (by exact_mod_cast hd0.ne') hz0
  rw [pow_mul]
  congr 1
  rw [mul_pow, inv_pow, csqrt_sq' I_ne_zero, csqrt_sq' hw, Complex.inv_I]

#print axioms etaProd_W_even
