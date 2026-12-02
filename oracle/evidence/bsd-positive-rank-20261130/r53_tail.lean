
/- /solve#2 step 20: En_bad_primes REDUCED to the additive-reduction vanishing of E_n's own coefficients.
The χ side (χ_n(p) = 0 for p | n) and the 32a side at 2 are proved. -/

/-- GAP A: E_n's Dirichlet coefficients vanish at every prime power above p | n (additive reduction). -/
theorem En_LFunction_bad_odd (n : ℕ) (p k : ℕ) (hp : p.Prime) (hpn : (p : ℤ) ∣ (n : ℤ)) (hk : 1 ≤ k) :
    (EnQ n).LFunction (p ^ k) = 0 := by
  sorry

/-- GAP B: E_n's Dirichlet coefficients vanish at 2^k (additive reduction at 2, Δ = 64n⁶). -/
theorem En_LFunction_bad_two (n : ℕ) (k : ℕ) (hk : 1 ≤ k) : (EnQ n).LFunction (2 ^ k) = 0 := by
  sorry

theorem chiJ_bad (n p : ℕ) (hn0 : n ≠ 0) (hp : p.Prime) (hpn : (p : ℤ) ∣ (n : ℤ)) : χJ n p = 0 := by
  haveI : NeZero n := ⟨hn0⟩
  change jacobiSym (p : ℤ) n = 0
  rw [jacobiSym.eq_zero_iff_not_coprime]
  intro hc
  have h := Int.dvd_coe_gcd (dvd_refl (p : ℤ)) hpn
  rw [hc] at h
  have : p ∣ 1 := by exact_mod_cast h
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

theorem En_bad_primes (n : ℕ) (hn4 : n % 4 = 1) :
    ∀ (p k : ℕ), p.Prime → ¬ (p ≠ 2 ∧ ¬ (p : ℤ) ∣ (n : ℤ)) →
      (EnQ n).LFunction (p ^ k) = χJ n p ^ k * E32Q.LFunction (p ^ k) := by
  intro p k hp hbad
  rcases k with _ | k
  · simp only [pow_zero]
    rw [(WeierstrassCurve.LFunction_isMultiplicative _).map_one,
      (WeierstrassCurve.LFunction_isMultiplicative _).map_one, one_mul]
  · by_cases h2 : p = 2
    · subst h2
      rw [En_LFunction_bad_two n (k + 1) (by omega), E32_LFunction_ppow_zero (k + 1) (by omega), mul_zero]
    · have hpn : (p : ℤ) ∣ (n : ℤ) := by tauto
      rw [En_LFunction_bad_odd n p (k + 1) hp hpn (by omega), chiJ_bad n p (by omega) hp hpn, zero_pow (by omega), zero_mul]

/-- THE FAMILY CLOSE (coefficient side): L(E_n) = χ_n · L(32a) for every n ≡ 1 mod 4. OPEN only at GAP A/B. -/
theorem En_family_coeff (n : ℕ) (hn4 : n % 4 = 1) (m : ℕ) (hm : m ≠ 0) :
    (EnQ n).LFunction m = χJ n m * E32Q.LFunction m :=
  En_coeff_match_J n hn4 (En_bad_primes n hn4) m hm

#print axioms chiJ_bad
#print axioms En_family_coeff
