
/- /solve#3 step 12: GAP (i) re-aimed - no Jacobsthal sum needed. For p ≡ 1 mod 4 the affine count of y² = x³ - x
is ≡ 3 mod 4 (3 points with y = 0; the rest in free orbits of (x,y) ↦ (-x, i·y), i² = -1, of size 4). Then a_p ≡ 2
mod 4 ≠ 0. Arithmetic half PROVED; the orbit count is the remaining gap. -/
theorem E32_ap_ne_zero_of_count_mod4 (p : ℕ) [hF : Fact p.Prime] (h4 : p % 4 = 1)
    (hcnt : (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1).card % 4 = 3) :
    E32Q.LFunction p ≠ 0 := by
  have hp := hF.out
  have h2 : p ≠ 2 := by omega
  intro h0
  rw [E32_ap_formula p hp h2] at h0
  have hc := E32_red_count_odd p h2
  simp only at hc
  rw [hc] at h0
  have hz : ((Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1).card : ℤ) = (p : ℤ) := by
    push_cast at h0; linarith
  have hcp : (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1).card = p := by
    exact_mod_cast hz
  rw [hcp] at hcnt
  omega

/-- GAP (orbit count): affine count ≡ 3 mod 4 at p ≡ 1 mod 4. -/
theorem E32_affine_count_mod4 (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 1) :
    (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1).card % 4 = 3 := by
  sorry

theorem E32_ap_ne_zero_one_mod_four'' (p : ℕ) (hp : p.Prime) (h4 : p % 4 = 1) : E32Q.LFunction p ≠ 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  exact E32_ap_ne_zero_of_count_mod4 p h4 (E32_affine_count_mod4 p h4)

#print axioms E32_ap_ne_zero_of_count_mod4
#print axioms E32_ap_ne_zero_one_mod_four''
