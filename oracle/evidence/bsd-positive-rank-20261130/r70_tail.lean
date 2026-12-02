
/- /solve#3 step 6 (/thinkbigger): GENUINELY NON-ISOGENOUS, certified by L-functions. a_p(E_n) = (n/p)·a_p(32a)
for every n and every p ∤ 2n (En_count_twist), so E_n and E_m have DIFFERENT L-functions as soon as one good
prime separates their quadratic characters and a_p(32a) ≠ 0. Isogenous curves share L-functions. -/
theorem En_LFunction_prime_twist (n : ℤ) (p : ℕ) [hpF : Fact p.Prime] (hp2 : p ≠ 2) (hpn : ¬ (p : ℤ) ∣ n) :
    (EnQ n).LFunction p = quadraticChar (ZMod p) (n : ZMod p) * E32Q.LFunction p := by
  rw [En_ap_formula n p hpF.out hp2 hpn, E32_ap_formula p hpF.out hp2]
  exact En_count_twist n p hp2 hpn

theorem En_LFunction_ne (n m : ℤ) (p : ℕ) [hpF : Fact p.Prime] (hp2 : p ≠ 2)
    (hpn : ¬ (p : ℤ) ∣ n) (hpm : ¬ (p : ℤ) ∣ m)
    (hχ : quadraticChar (ZMod p) (n : ZMod p) ≠ quadraticChar (ZMod p) (m : ZMod p))
    (hap : E32Q.LFunction p ≠ 0) :
    (EnQ n).LFunction p ≠ (EnQ m).LFunction p := by
  rw [En_LFunction_prime_twist n p hp2 hpn, En_LFunction_prime_twist m p hp2 hpm]
  intro h
  exact hχ (mul_right_cancel₀ hap h)

/-- Distinct L-functions for two members of the congruent family: the non-isogeny certificate. -/
theorem En_LFunction_distinct (n m : ℤ)
    (hsep : ∃ p : ℕ, ∃ _ : Fact p.Prime, p ≠ 2 ∧ ¬ (p : ℤ) ∣ n ∧ ¬ (p : ℤ) ∣ m ∧
      quadraticChar (ZMod p) (n : ZMod p) ≠ quadraticChar (ZMod p) (m : ZMod p) ∧ E32Q.LFunction p ≠ 0) :
    (EnQ n).LFunction ≠ (EnQ m).LFunction := by
  obtain ⟨p, hpF, hp2, hpn, hpm, hχ, hap⟩ := hsep
  intro h
  exact En_LFunction_ne n m p hp2 hpn hpm hχ hap (by rw [h])

#print axioms En_LFunction_distinct
