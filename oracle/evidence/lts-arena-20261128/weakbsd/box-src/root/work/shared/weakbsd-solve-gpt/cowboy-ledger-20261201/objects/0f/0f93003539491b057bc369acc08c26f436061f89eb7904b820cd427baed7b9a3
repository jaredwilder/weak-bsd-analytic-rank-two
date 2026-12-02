
/- /solve#2 step 18 (/thinkbigger): discharge the Hecke recursion and a_p formula for EVERY E_n,
so the family coefficient match carries only reciprocity + bad primes. -/
section EnLF
open IsDedekindDomain NumberField WeierstrassCurve IsLocalRing

theorem En_place_facts (n : ℤ) (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (hpn : ¬ (p : ℤ) ∣ n) :
    let v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm (⟨p, hp⟩ : Nat.Primes)
    (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p ∧
    (((EnQ n).baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
      (v.adicCompletionIntegers ℚ) := by
  haveI : Fact p.Prime := ⟨hp⟩
  intro v
  exact ⟨congrArg Subtype.val (Equiv.apply_symm_apply _ _), En_good_at n v (En_disc_not_mem n p h2 hpn)⟩

theorem En_LFunction_rec (n : ℤ) (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (hpn : ¬ (p : ℤ) ∣ n) (k : ℕ) :
    (EnQ n).LFunction (p ^ (k + 2)) =
      (EnQ n).LFunction p * (EnQ n).LFunction (p ^ (k + 1)) - (p : ℤ) * (EnQ n).LFunction (p ^ k) := by
  obtain ⟨hpv, hg⟩ := En_place_facts n p hp h2 hpn
  have := WeierstrassCurve.LFunction_rec_of_good (EnQ n) _ hg k
  rw [hpv] at this
  exact this

theorem En_ap_formula (n : ℤ) (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (hpn : ¬ (p : ℤ) ∣ n) :
    let v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hp⟩
    (EnQ n).LFunction p = (p : ℤ) + 1 - Nat.card ((((EnQ n).baseChange (v.adicCompletion ℚ)).minimal
        (v.adicCompletionIntegers ℚ)).reduction (v.adicCompletionIntegers ℚ)).toAffine.Point := by
  intro v
  obtain ⟨hpv, hg⟩ := En_place_facts n p hp h2 hpn
  have h := WeierstrassCurve.LFunction_apply_prime_of_good (EnQ n) v hg
  rw [hpv] at h
  exact h

/-- **FAMILY COEFFICIENT MATCH v2**: only reciprocity (hχ) and bad primes (hbad) remain per n. -/
theorem En_coeff_match_v2 (n : ℤ) (χ : ℕ →* ℤ)
    (hχ : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ¬ (p : ℤ) ∣ n →
      χ p = quadraticChar (ZMod p) (n : ZMod p))
    (hbad : ∀ (p k : ℕ), p.Prime → ¬ (p ≠ 2 ∧ ¬ (p : ℤ) ∣ n) →
      (EnQ n).LFunction (p ^ k) = χ p ^ k * E32Q.LFunction (p ^ k))
    (m : ℕ) (hm : m ≠ 0) : (EnQ n).LFunction m = χ m * E32Q.LFunction m :=
  En_coeff_match n χ hχ (fun p k hp h2 hpn => En_LFunction_rec n p hp h2 hpn k)
    (fun p hp h2 hpn => En_ap_formula n p hp h2 hpn) hbad m hm
end EnLF

#print axioms En_coeff_match_v2
