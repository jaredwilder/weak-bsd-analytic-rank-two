import FearlessSquarefreeMoments
/-! Remove the congruence-one-mod-four restriction using CM vanishing at inert primes.
This is needed for the genuine -31 auxiliary twist of E2605. -/
namespace GPT62AuxTwist
open FearlessSquarefreeCoeff
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem bad_primes_odd_squarefree (n : ℕ) (hn : Odd n) (hsq : Squarefree n) (h3n : ¬ 3 ∣ n) :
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
        have := Nat.odd_iff.mp hn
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
      have hn0 : n ≠ 0 := by have := Nat.odd_iff.mp hn; omega
      rw [En_LFunction_ppow_odd p hp n m (by rw [hm]; push_cast; ring) hpm h2 h3 (k + 1) (by omega),
        chiJ_bad n p hn0 hp hpn, zero_pow (by omega), zero_mul]

theorem coeff_odd_squarefree (n : ℕ) (hn : Odd n) (hsq : Squarefree n) (h3n : ¬ 3 ∣ n)
    (m : ℕ) (hm : m ≠ 0) : (EnQ n).LFunction m = χJ n m * E32Q.LFunction m := by
  apply LFunction_twist (EnQ n) E32Q (χJ n) (fun p => p ≠ 2 ∧ ¬ (p : ℤ) ∣ (n : ℤ)) (fun p => (p : ℤ)) _ _ _ _ (bad_primes_odd_squarefree n hn hsq h3n) m hm
  · intro p hp hg
    have hc : p.Coprime n := hp.coprime_iff_not_dvd.mpr (by intro h; exact hg.2 (by exact_mod_cast h))
    rw [← sq]
    apply jacobiSym.sq_one
    rw [Int.gcd_eq_natAbs_gcd_natAbs]
    simpa using hc
  · intro p k hp hg
    simpa [if_neg hg.1] using E32_LFunction_rec p hp k
  · intro p k hp hg
    exact En_LFunction_rec n p hp hg.1 hg.2 k
  · intro p hp hg
    haveI : Fact p.Prime := ⟨hp⟩
    have hrel : (EnQ n).LFunction p = quadraticChar (ZMod p) ((n : ℤ) : ZMod p) * E32Q.LFunction p := by
      rw [En_ap_formula n p hp hg.1 hg.2, E32_ap_formula p hp hg.1]
      exact En_count_twist n p hg.1 hg.2
    have hodd := hp.odd_of_ne_two hg.1
    by_cases h4 : p % 4 = 1
    · have hr := jacobiSym.quadratic_reciprocity_one_mod_four' (a:=n) (b:=p) hn h4
      have he : χJ n p = quadraticChar (ZMod p) ((n : ℤ) : ZMod p) := by
        change jacobiSym (p : ℤ) n = _
        rw [← hr, ← jacobiSym.legendreSym.to_jacobiSym]
        rfl
      rw [he]; exact hrel
    · have hp3 : p % 4 = 3 := by have := Nat.odd_iff.mp hodd; omega
      have hz : E32Q.LFunction p = 0 := by
        rw [E32_LFunction_eq_hc]
        simpa using (hc_inert_pow hp3 0).2
      rw [hrel,hz,mul_zero,mul_zero]

#print axioms bad_primes_odd_squarefree
#print axioms coeff_odd_squarefree
end GPT62AuxTwist
