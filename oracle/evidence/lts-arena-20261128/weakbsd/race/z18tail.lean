
/- /solve#3 step 20 (/thinkbigger): at a PRIME p, the normalized Gaussian integers of norm p are z and z̄ only
   (prime norm ⇒ prime element; unit cancellation). hc p = z + z̄ = 2 Re z follows. -/
lemma prime_of_norm_prime {z : GaussianInt} (hp : (Zsqrtd.norm z).natAbs.Prime) : Prime z := by
  rw [← irreducible_iff_prime]
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · rw [← Zsqrtd.norm_eq_one_iff] at hu
    rw [hu] at hp; exact Nat.not_prime_one hp
  · rw [hab, Zsqrtd.norm_mul, Int.natAbs_mul, Nat.prime_mul_iff] at hp
    rcases hp with ⟨-, h1⟩ | ⟨-, h1⟩
    · right; exact Zsqrtd.norm_eq_one_iff.mp h1
    · left; exact Zsqrtd.norm_eq_one_iff.mp h1

theorem gaussS_prime_unique {p : ℕ} (hp : p.Prime) {z z' : GaussianInt}
    (hz : z ∈ gaussS p) (hz' : z' ∈ gaussS p) : z' = z ∨ z' = star z := by
  obtain ⟨Nz, Dz⟩ := gaussS_spec hz
  obtain ⟨Nz', Dz'⟩ := gaussS_spec hz'
  have hpz : Prime z := prime_of_norm_prime (by rw [Nz]; simpa using hp)
  have hdiv : z ∣ z' * star z' := by
    rw [← Zsqrtd.norm_eq_mul_conj, Nz', ← Nz, Zsqrtd.norm_eq_mul_conj]
    exact dvd_mul_right z (star z)
  have hn0 : Zsqrtd.norm z ≠ 0 := by rw [Nz]; exact_mod_cast hp.ne_zero
  rcases hpz.dvd_or_dvd hdiv with ⟨w, hw⟩ | ⟨w, hw⟩
  · left
    have hnw : Zsqrtd.norm w = 1 := by
      have := congrArg Zsqrtd.norm hw
      rw [Zsqrtd.norm_mul, Nz', ← Nz] at this
      apply mul_left_cancel₀ hn0; rw [mul_one]; exact this.symm
    have := normdG_unit_eq_one Dz (hw ▸ Dz') hnw
    rw [hw, this, mul_one]
  · right
    have hnw : Zsqrtd.norm w = 1 := by
      have := congrArg Zsqrtd.norm hw
      rw [Zsqrtd.norm_mul, Zsqrtd.norm_conj, Nz', ← Nz] at this
      apply mul_left_cancel₀ hn0; rw [mul_one]; exact this.symm
    have := normdG_unit_eq_one Dz (hw ▸ normdG_star Dz') hnw
    rw [this, mul_one] at hw
    rw [← hw, star_star]

#print axioms gaussS_prime_unique
