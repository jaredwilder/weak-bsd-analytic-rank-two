import Mathlib

/- /solve#3: dirichlet_separate for the prime family. For distinct primes n, m ≡ 1 mod 4, Dirichlet's theorem
(Mathlib, primes in AP) + CRT give a prime p ≡ 1 mod 4, p ≡ non-residue mod n, p ≡ 1 mod m; quadratic
reciprocity then makes χ_p(n) = -1 ≠ 1 = χ_p(m). This is the exact hypothesis shape of dirichlet_separate
(t3_r72k.lean) restricted to the family, feeding En_LFunction_distinct (pairwise distinct L-functions). -/
theorem dirichlet_separate_primes (n m : ℕ) (hn : n.Prime) (hm : m.Prime) (hn4 : n % 4 = 1)
    (hm4 : m % 4 = 1) (hne : n ≠ m) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ ¬ (p : ℤ) ∣ (n : ℤ) ∧ ¬ (p : ℤ) ∣ (m : ℤ) ∧
      ∀ _ : Fact p.Prime, quadraticChar (ZMod p) ((n : ℤ) : ZMod p) ≠ quadraticChar (ZMod p) ((m : ℤ) : ZMod p) := by
  haveI : Fact n.Prime := ⟨hn⟩
  haveI : Fact m.Prime := ⟨hm⟩
  haveI : NeZero n := ⟨hn.ne_zero⟩
  have hn2 : n ≠ 2 := by omega
  have hm2 : m ≠ 2 := by omega
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one (F := ZMod n) (by rw [ZMod.ringChar_zmod_n]; exact hn2)
  have ha0 : (a.val : ZMod n) = a := ZMod.natCast_zmod_val a
  have hav : a.val ≠ 0 := by
    intro h
    rw [ZMod.val_eq_zero] at h
    rw [h, quadraticChar_zero] at ha
    norm_num at ha
  have havlt : a.val < n := ZMod.val_lt a
  have hcop4 : Nat.Coprime 4 n := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hn]
    intro h
    have := Nat.le_of_dvd (by norm_num) h
    have := hn.two_le
    omega
  have hcopmn : Nat.Coprime m n := (Nat.coprime_primes hm hn).mpr (Ne.symm hne)
  have hcop : Nat.Coprime (4 * m) n := Nat.Coprime.mul hcop4 hcopmn
  obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder hcop 1 a.val
  have hq0 : 0 < 4 * m * n := by have := hm.pos; have := hn.pos; positivity
  haveI : NeZero (4 * m * n) := ⟨hq0.ne'⟩
  have hck1 : Nat.Coprime k (4 * m) := by
    unfold Nat.Coprime
    rw [Nat.ModEq.gcd_eq hk1]
    simp
  have hck2 : Nat.Coprime k n := by
    unfold Nat.Coprime
    rw [Nat.ModEq.gcd_eq hk2]
    have : Nat.Coprime a.val n :=
      Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hn).mpr (fun h => hav (Nat.eq_zero_of_dvd_of_lt h havlt)))
    exact this
  have hu : IsUnit (k : ZMod (4 * m * n)) := (ZMod.isUnit_iff_coprime k (4 * m * n)).mpr (Nat.Coprime.mul_right hck1 hck2)
  obtain ⟨p, hpgt, hp, hpk⟩ := Nat.forall_exists_prime_gt_and_eq_mod hu (n + m)
  have hpk' : p ≡ k [MOD 4 * m * n] := (ZMod.natCast_eq_natCast_iff p k (4 * m * n)).mp hpk
  have hp1 : p ≡ 1 [MOD 4 * m] := (hpk'.of_mul_right n).trans hk1
  have hpa : p ≡ a.val [MOD n] := (hpk'.of_mul_left (4 * m)).trans hk2
  have hp4 : p % 4 = 1 := by
    have h := hp1.of_mul_right m
    unfold Nat.ModEq at h
    simpa using h
  have hpm : p ≡ 1 [MOD m] := hp1.of_mul_left 4
  refine ⟨p, hp, hp4, ?_, ?_, ?_⟩
  · intro h
    have h' := Int.natCast_dvd_natCast.mp h
    have := Nat.le_of_dvd hn.pos h'
    omega
  · intro h
    have h' := Int.natCast_dvd_natCast.mp h
    have := Nat.le_of_dvd hm.pos h'
    omega
  · intro hF
    haveI : Fact p.Prime := hF
    have e1 : quadraticChar (ZMod p) ((n : ℤ) : ZMod p) = legendreSym p n := rfl
    have e2 : quadraticChar (ZMod p) ((m : ℤ) : ZMod p) = legendreSym p m := rfl
    rw [e1, e2, ← legendreSym.quadratic_reciprocity_one_mod_four hp4 hn2,
      ← legendreSym.quadratic_reciprocity_one_mod_four hp4 hm2]
    have hn' : legendreSym n (p : ℤ) = -1 := by
      rw [legendreSym.mod, show ((p : ℤ) % (n : ℤ)) = ((a.val : ℤ) % (n : ℤ)) by
        have := hpa; unfold Nat.ModEq at this; exact_mod_cast this, ← legendreSym.mod]
      show quadraticChar (ZMod n) (((a.val : ℕ) : ℤ) : ZMod n) = -1
      rw [Int.cast_natCast, ha0, ha]
    have hm' : legendreSym m (p : ℤ) = 1 := by
      rw [legendreSym.mod, show ((p : ℤ) % (m : ℤ)) = ((1 : ℕ) : ℤ) % (m : ℤ) by
        have := hpm; unfold Nat.ModEq at this; exact_mod_cast this]
      rw [← legendreSym.mod]
      simp [legendreSym.at_one]
    rw [hn', hm']
    norm_num

#print axioms dirichlet_separate_primes

/-- infinitely many primes ≡ 5 mod 8 (Dirichlet, Mathlib): the family is infinite. -/
theorem infinite_primes_five_mod_eight : {p : ℕ | p.Prime ∧ p % 8 = 5}.Infinite := by
  have hu : IsUnit (5 : ZMod 8) := by decide
  refine Set.infinite_of_not_bddAbove ?_
  rintro ⟨B, hB⟩
  obtain ⟨p, hpgt, hp, hpk⟩ := Nat.forall_exists_prime_gt_and_eq_mod hu B
  have hp8 : p % 8 = 5 := by
    have := (ZMod.natCast_eq_natCast_iff' p 5 8).mp (by simpa using hpk)
    simpa using this
  have := hB ⟨hp, hp8⟩
  omega

#print axioms infinite_primes_five_mod_eight
