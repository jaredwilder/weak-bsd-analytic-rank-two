
/- /solve#2 step 17: THE FAMILY TWIST at every good prime, for EVERY n (general theorem, real proof):
a_p(E_n) = (n/p)·a_p(32a) on Mathlib's minimal reductions, p ∤ 2n. -/
section EnTwist
open Finset

theorem En_count_twist (n : ℤ) (p : ℕ) [hpF : Fact p.Prime] (hp2 : p ≠ 2) (hpn : ¬ (p : ℤ) ∣ n) :
    let v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hpF.out⟩
    (p : ℤ) + 1 - Nat.card ((((EnQ n).baseChange (v.adicCompletion ℚ)).minimal
        (v.adicCompletionIntegers ℚ)).reduction (v.adicCompletionIntegers ℚ)).toAffine.Point =
      quadraticChar (ZMod p) (n : ZMod p) *
        ((p : ℤ) + 1 - Nat.card (((E32Q.baseChange (v.adicCompletion ℚ)).minimal
          (v.adicCompletionIntegers ℚ)).reduction (v.adicCompletionIntegers ℚ)).toAffine.Point) := by
  intro v
  have h5 := En_red_count_all n p hp2 hpn
  have h1 := E32_red_count_odd p hp2
  simp only at h5 h1
  rw [h5, h1]
  have hne : (n : ZMod p) ≠ 0 := by
    intro h
    exact hpn ((ZMod.intCast_zmod_eq_zero_iff_dvd n p).1 h)
  have ht := affine_count_twist p hp2 (n : ZMod p) hne
  have hfil : (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1) =
      (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + (-1) * xy.1) := by
    apply Finset.filter_congr; intro xy _; constructor <;> intro h <;> linear_combination h
  have hfil2 : (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + ((-(n ^ 2) : ℤ) : ZMod p) * xy.1) =
      (univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + (-(n : ZMod p) ^ 2) * xy.1) := by
    apply Finset.filter_congr; intro xy _; push_cast; constructor <;> intro h <;> linear_combination h
  rw [hfil, hfil2]
  push_cast
  linear_combination -ht

/-- **THE FAMILY COEFFICIENT MATCH**: any χ agreeing with (n/p) at good primes and with the
bad-prime factors gives L(E_n) = χ·L(32a). Remaining per-n inputs: reciprocity (hχ) and bad primes (hbad). -/
theorem En_coeff_match (n : ℤ) (χ : ℕ →* ℤ)
    (hχ : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ¬ (p : ℤ) ∣ n →
      χ p = quadraticChar (ZMod p) (n : ZMod p))
    (hrecn : ∀ (p k : ℕ), p.Prime → p ≠ 2 → ¬ (p : ℤ) ∣ n →
      (EnQ n).LFunction (p ^ (k + 2)) =
        (EnQ n).LFunction p * (EnQ n).LFunction (p ^ (k + 1)) - (p : ℤ) * (EnQ n).LFunction (p ^ k))
    (hapn : ∀ (p : ℕ) (hp : p.Prime), p ≠ 2 → ¬ (p : ℤ) ∣ n →
      let v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hp⟩
      (EnQ n).LFunction p = (p : ℤ) + 1 - Nat.card ((((EnQ n).baseChange (v.adicCompletion ℚ)).minimal
        (v.adicCompletionIntegers ℚ)).reduction (v.adicCompletionIntegers ℚ)).toAffine.Point)
    (hbad : ∀ (p k : ℕ), p.Prime → ¬ (p ≠ 2 ∧ ¬ (p : ℤ) ∣ n) →
      (EnQ n).LFunction (p ^ k) = χ p ^ k * E32Q.LFunction (p ^ k))
    (m : ℕ) (hm : m ≠ 0) : (EnQ n).LFunction m = χ m * E32Q.LFunction m :=
  LFunction_twist (EnQ n) E32Q χ (fun p => p ≠ 2 ∧ ¬ (p : ℤ) ∣ n) (fun p => (p : ℤ))
    (fun p hp hg => by
      haveI : Fact p.Prime := ⟨hp⟩
      rw [hχ p hg.1 hg.2, ← sq]
      have hne : (n : ZMod p) ≠ 0 := fun h => hg.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd n p).1 h)
      exact quadraticChar_sq_one hne)
    (fun p k hp hg => by simpa [if_neg hg.1] using E32_LFunction_rec p hp k)
    (fun p k hp hg => hrecn p k hp hg.1 hg.2)
    (fun p hp hg => by
      haveI : Fact p.Prime := ⟨hp⟩
      rw [hapn p hp hg.1 hg.2, E32_ap_formula p hp hg.1, hχ p hg.1 hg.2]
      exact En_count_twist n p hg.1 hg.2)
    hbad m hm
end EnTwist

#print axioms En_count_twist
#print axioms En_coeff_match
