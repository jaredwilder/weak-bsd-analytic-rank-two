
/- /solve#3 step 11: GAP S (triangle_sep) attacked: reduced to (i) a_p(32a) ≠ 0 at primes p ≡ 1 mod 4 and
(ii) a Dirichlet prime p ≡ 1 mod 4 separating (n/p), (m/p). Real proof of the reduction. -/
theorem triangle_sep_of (n m : ℤ)
    (hap : ∀ p : ℕ, p.Prime → p % 4 = 1 → E32Q.LFunction p ≠ 0)
    (hdir : ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ ¬ (p : ℤ) ∣ n ∧ ¬ (p : ℤ) ∣ m ∧
      ∀ _ : Fact p.Prime, quadraticChar (ZMod p) (n : ZMod p) ≠ quadraticChar (ZMod p) (m : ZMod p)) :
    ∃ p : ℕ, ∃ _ : Fact p.Prime, p ≠ 2 ∧ ¬ (p : ℤ) ∣ n ∧ ¬ (p : ℤ) ∣ m ∧
      quadraticChar (ZMod p) (n : ZMod p) ≠ quadraticChar (ZMod p) (m : ZMod p) ∧ E32Q.LFunction p ≠ 0 := by
  obtain ⟨p, hp, h4, hn, hm, hχ⟩ := hdir
  haveI hF : Fact p.Prime := ⟨hp⟩
  exact ⟨p, hF, by omega, hn, hm, hχ hF, hap p hp h4⟩

/-- (i): a_p(32a) ≠ 0 for p ≡ 1 mod 4 (p = a²+b², a_p = ±2a with a odd). OPEN. -/
theorem E32_ap_ne_zero_one_mod_four (p : ℕ) (hp : p.Prime) (h4 : p % 4 = 1) : E32Q.LFunction p ≠ 0 := by
  sorry

/-- (ii): Dirichlet separation for distinct square classes. OPEN. -/
theorem dirichlet_separate (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0) (hnm : ¬ IsSquare (n * m)) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ ¬ (p : ℤ) ∣ n ∧ ¬ (p : ℤ) ∣ m ∧
      ∀ _ : Fact p.Prime, quadraticChar (ZMod p) (n : ZMod p) ≠ quadraticChar (ZMod p) (m : ZMod p) := by
  sorry

/-- non-isogeny certificate for the family, routed through (i) + (ii). -/
theorem triangle_distinct_L (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0) (hnm : ¬ IsSquare (n * m)) :
    (EnQ n).LFunction ≠ (EnQ m).LFunction :=
  En_LFunction_distinct n m (triangle_sep_of n m E32_ap_ne_zero_one_mod_four (dirichlet_separate n m hn hm hnm))

#print axioms triangle_sep_of
#print axioms triangle_distinct_L
