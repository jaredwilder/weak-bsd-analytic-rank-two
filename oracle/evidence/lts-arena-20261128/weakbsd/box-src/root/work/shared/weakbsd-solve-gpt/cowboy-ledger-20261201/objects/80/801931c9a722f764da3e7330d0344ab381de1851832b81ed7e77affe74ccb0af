import FormalConjectures.Millennium.BSD
/-! /solve#2 step 20 (/thinkbigger): INERT PRIMES. For a prime p ≡ 3 mod 4, p ∣ a² + b² forces p ∣ a and p ∣ b
(−1 is a non-square mod p). So every Gaussian norm p^k is p^(k/2)·unit, and the Hecke coefficient at p^k is
forced, with no ideal theory. -/

theorem inert_dvd {p : ℕ} [hp : Fact p.Prime] (h3 : p % 4 = 3) {a b : ℤ} (h : (p : ℤ) ∣ a ^ 2 + b ^ 2) :
    (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b := by
  have hz : ((a : ZMod p)) ^ 2 + ((b : ZMod p)) ^ 2 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ 2 + b ^ 2) p).mpr h
    push_cast at this; exact this
  have hns : ¬ IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]; omega
  have hb : (b : ZMod p) = 0 := by
    by_contra hb
    apply hns
    refine ⟨(a : ZMod p) / (b : ZMod p), ?_⟩
    field_simp
    linear_combination -hz
  have ha : (a : ZMod p) = 0 := by
    rw [hb] at hz; simpa using hz
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha, (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb⟩
