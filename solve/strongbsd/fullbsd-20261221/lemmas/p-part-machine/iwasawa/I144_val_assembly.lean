import Mathlib

/-! Assembling p-parts: positive rationals compared prime by prime. If v_p(x) <= v_p(y) at every prime,
then y/x is a positive integer, so x <= y. Applied to x = #Sha and y = the BSD quotient (rational at rank 0),
the per-prime Sha inequalities (sha_p_upper / sha_p_lower) assemble into LC38a's real inequalities. -/

/-- a positive rational with nonnegative valuation at every prime is a positive integer, hence >= 1. -/
theorem one_le_of_padicVal_nonneg {z : ℚ} (hz : 0 < z)
    (h : ∀ p : ℕ, p.Prime → 0 ≤ padicValRat p z) : 1 ≤ z := by
  have hd : z.den = 1 := by
    by_contra hden
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hden
    haveI := Fact.mk hp
    have hnum : ¬ (p : ℤ) ∣ z.num := by
      intro hn
      have h1 : p ∣ z.num.natAbs := Int.natCast_dvd.mp hn
      have hcop : Nat.Coprime p z.den := Nat.Coprime.coprime_dvd_left h1 z.reduced
      exact (hp.coprime_iff_not_dvd.mp hcop) hpd
    have hv := h p hp
    unfold padicValRat at hv
    rw [padicValInt.eq_zero_of_not_dvd hnum] at hv
    have := one_le_padicValNat_of_dvd z.den_pos.ne' hpd
    omega
  have hn : 0 < z.num := Rat.num_pos.mpr hz
  rw [← Rat.coe_int_num_of_den_eq_one hd]
  have : (1 : ℤ) ≤ z.num := by omega
  exact_mod_cast this

/-- **prime-by-prime comparison**: for positive rationals, v_p(x) <= v_p(y) at every prime gives x <= y. -/
theorem le_of_padicVal_le {x y : ℚ} (hx : 0 < x) (hy : 0 < y)
    (h : ∀ p : ℕ, p.Prime → padicValRat p x ≤ padicValRat p y) : x ≤ y := by
  have hz : 0 < y / x := div_pos hy hx
  have h1 : 1 ≤ y / x := by
    refine one_le_of_padicVal_nonneg hz fun p hp => ?_
    haveI := Fact.mk hp
    rw [padicValRat.div hy.ne' hx.ne']
    have := h p hp
    omega
  exact (one_le_div hx).mp h1

/-- **prime-by-prime equality**: positive rationals with the same valuation at every prime are equal. -/
theorem eq_of_padicVal_eq {x y : ℚ} (hx : 0 < x) (hy : 0 < y)
    (h : ∀ p : ℕ, p.Prime → padicValRat p x = padicValRat p y) : x = y :=
  le_antisymm (le_of_padicVal_le hx hy fun p hp => (h p hp).le)
    (le_of_padicVal_le hy hx fun p hp => (h p hp).ge)

/-- **the Sha upper inequality from its p-parts, in the reals**: if X is a positive rational and
v_p(#Sha) <= v_p(X) at every prime, then (#Sha : R) <= X. -/
theorem sha_le_of_p_parts (n : ℕ) (hn : 0 < n) {X : ℚ} (hX : 0 < X)
    (h : ∀ p : ℕ, p.Prime → padicValRat p n ≤ padicValRat p X) : (n : ℝ) ≤ (X : ℝ) := by
  have := le_of_padicVal_le (x := (n : ℚ)) (by exact_mod_cast hn) hX h
  exact_mod_cast this

/-- **the Sha lower inequality from its p-parts, in the reals**. -/
theorem le_sha_of_p_parts (n : ℕ) (hn : 0 < n) {X : ℚ} (hX : 0 < X)
    (h : ∀ p : ℕ, p.Prime → padicValRat p X ≤ padicValRat p n) : (X : ℝ) ≤ (n : ℝ) := by
  have := le_of_padicVal_le (y := (n : ℚ)) hX (by exact_mod_cast hn) h
  exact_mod_cast this

#print axioms le_of_padicVal_le
#print axioms eq_of_padicVal_eq
#print axioms sha_le_of_p_parts
#print axioms le_sha_of_p_parts
