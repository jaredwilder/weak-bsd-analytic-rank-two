
/- /solve#3 step 2: THE FAMILY COEFFICIENT CLOSE, no sorry: for every squarefree n ≡ 1 mod 4 with 3 ∤ n,
L(E_n) = χ_n · L(32a) on every Dirichlet coefficient. -/
theorem En_LFunction_ppow_odd (p : ℕ) (hp : p.Prime) (n m : ℤ) (hnm : n = p * m) (hm : ¬ (p : ℤ) ∣ m)
    (h2 : p ≠ 2) (h3 : p ≠ 3) (k : ℕ) (hk : 1 ≤ k) : (EnQ n).LFunction (p ^ k) = 0 := by
  set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm (⟨p, hp⟩ : Nat.Primes)
  have hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hv : v.asIdeal = Ideal.span {((p : ℤ) : NumberField.RingOfIntegers ℚ)} := by
    rw [place_asIdeal_eq, hpv]
  exact En_LFunction_odd_pow v p hp n m hnm hm h2 h3 hv hpv k hk

theorem En_bad_primes_sqfree (n : ℕ) (hn4 : n % 4 = 1) (hsq : Squarefree n) (h3n : ¬ 3 ∣ n) :
    ∀ (p k : ℕ), p.Prime → ¬ (p ≠ 2 ∧ ¬ (p : ℤ) ∣ (n : ℤ)) →
      (EnQ n).LFunction (p ^ k) = χJ n p ^ k * E32Q.LFunction (p ^ k) := by
  intro p k hp hbad
  rcases k with _ | k
  · simp only [pow_zero]
    rw [(WeierstrassCurve.LFunction_isMultiplicative _).map_one,
      (WeierstrassCurve.LFunction_isMultiplicative _).map_one, one_mul]
  · by_cases h2 : p = 2
    · subst h2
      have hodd : ¬ (2 : ℤ) ∣ ((n : ℕ) : ℤ) := by
        intro h
        have h' : (2 : ℕ) ∣ n := by exact_mod_cast h
        omega
      rw [En_LFunction_ppow_two n hodd (k + 1) (by omega), E32_LFunction_ppow_zero (k + 1) (by omega), mul_zero]
    · have hpn : (p : ℤ) ∣ (n : ℤ) := by tauto
      have hpn' : p ∣ n := by exact_mod_cast hpn
      obtain ⟨m, hm⟩ := hpn'
      have h3 : p ≠ 3 := by rintro rfl; exact h3n ⟨m, hm⟩
      have hpm : ¬ (p : ℤ) ∣ (m : ℤ) := by
        intro hd
        have hd' : p ∣ m := by exact_mod_cast hd
        obtain ⟨j, hj⟩ := hd'
        have := hsq p ⟨j, by rw [hm, hj]; ring⟩
        exact hp.one_lt.ne' (Nat.isUnit_iff.mp this)
      rw [En_LFunction_ppow_odd p hp n m (by rw [hm]; push_cast; ring) hpm h2 h3 (k + 1) (by omega),
        chiJ_bad n p (by omega) hp hpn, zero_pow (by omega), zero_mul]

/-- **THE FAMILY COEFFICIENT CLOSE**: CLEAN for every squarefree n ≡ 1 mod 4, 3 ∤ n. -/
theorem En_family_coeff_sqfree (n : ℕ) (hn4 : n % 4 = 1) (hsq : Squarefree n) (h3n : ¬ 3 ∣ n)
    (m : ℕ) (hm : m ≠ 0) : (EnQ n).LFunction m = χJ n m * E32Q.LFunction m :=
  En_coeff_match_J n hn4 (En_bad_primes_sqfree n hn4 hsq h3n) m hm

#print axioms En_family_coeff_sqfree
