
/- /solve#4 step 1 (/impossible): SPLIT-PRIME VALUE - at a prime p with a normalized z of norm p,
   gaussS p = {z, z̄} exactly (z ≠ z̄ since p is not a square) and hc p = 2 Re z. -/
theorem hc_prime_eq_two_re {p : ℕ} (hp : p.Prime) {z : GaussianInt} (hz : z ∈ gaussS p) :
    hc p = 2 * z.re := by
  have hsub : gaussS p = {z, star z} := by
    ext w
    constructor
    · intro hw
      rcases gaussS_prime_unique hp hz hw with h | h <;> simp [h]
    · intro hw
      rw [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hz
      · exact star_mem_gaussS hz
  have hne : z ≠ star z := by
    intro h
    have him : z.im = 0 := by
      have := congrArg Zsqrtd.im h
      rw [Zsqrtd.im_star] at this
      omega
    obtain ⟨Nz, -⟩ := gaussS_spec hz
    rw [Zsqrtd.norm_def, him] at Nz
    have hk : z.re.natAbs * z.re.natAbs = p := by
      have : z.re * z.re = (p : ℤ) := by linarith
      have h2 := congrArg Int.natAbs this
      rw [Int.natAbs_mul] at h2
      simpa using h2
    rw [← hk, Nat.prime_mul_iff] at hp
    rcases hp with ⟨hp1, h1⟩ | ⟨hp1, h1⟩ <;> (rw [h1] at hp1; exact Nat.not_prime_one hp1)
  rw [hc_eq_gauss, hsub, Finset.sum_pair hne, Zsqrtd.re_star]
  ring

#print axioms hc_prime_eq_two_re
