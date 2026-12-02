
/- /solve#3 step 11: attack GAP (i) of BSD_family_close at its precise core. a_p(32a) = 0 at p ≡ 1 mod 4 would force
#E32(F_p) = p + 1; via E32_red_count_odd that is an affine count of exactly p. The remaining gap is the
Jacobsthal-sum fact: for p ≡ 1 mod 4 the affine count of y² = x³ - x is p - 2a with p = a² + b², a odd (≠ p). -/
theorem E32_ap_ne_zero_one_mod_four' (p : ℕ) (hp : p.Prime) (h4 : p % 4 = 1) : E32Q.LFunction p ≠ 0 := by
  haveI hF : Fact p.Prime := ⟨hp⟩
  have h2 : p ≠ 2 := by omega
  intro h0
  rw [E32_ap_formula p hp h2] at h0
  have hc := E32_red_count_odd p h2
  simp only at hc
  rw [hc] at h0
  have hcount : ((Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1).card : ℤ) = p := by
    push_cast at h0; linarith
  -- GAP (Jacobsthal): for p ≡ 1 mod 4 the affine count of y² = x³ - x is never exactly p.
  sorry

#print axioms E32_ap_ne_zero_one_mod_four'
