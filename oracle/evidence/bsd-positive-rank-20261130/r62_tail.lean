
/- /solve#3: THE FROZEN TARGET itself - infinitely many congruent curves with weak BSD - proved from
family_weakBSD_of_inputs, OPEN only at the per-n input (pair + log-moment + rank), split field by field. -/
theorem En_input_exists (n : ℕ) (hn : n ∈ famS) : Nonempty (EnInput n) := by
  obtain ⟨hp, h8⟩ := hn
  -- coefficients are CLEAN for these n (squarefree, ≡ 1 mod 4, 3 ∤ n): the pair's hser comes from them
  have hcoeff : ∀ m : ℕ, m ≠ 0 → (EnQ n).LFunction m = χJ n m * E32Q.LFunction m := by
    intro m hm
    refine En_family_coeff_sqfree n (by omega) hp.squarefree ?_ m hm
    intro h3
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h3
    omega
  -- GAP: the ε = -1 self-dual pair with nonzero log-moment, and rank 1, for E_n
  sorry

/-- **THE FROZEN FAMILY TARGET**: infinitely many genuinely distinct congruent curves E_n satisfy weak BSD. -/
theorem family_weakBSD :
    famS.Infinite ∧ ∀ n ∈ famS, WeierstrassCurve.Affine.NumberField.WeakBSD (EnQ n).toAffine :=
  family_weakBSD_of_inputs (fun n hn => (En_input_exists n hn).some)

#print axioms family_weakBSD
