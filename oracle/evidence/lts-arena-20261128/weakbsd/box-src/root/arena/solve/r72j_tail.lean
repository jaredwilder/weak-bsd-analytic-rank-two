
/- /solve#3 step 13: the affine count of y² = x³ - x is ≡ 3 mod 4 for every prime p ≡ 1 mod 4, SORRY-FREE
(E32_yzero_card + E32_ynz_card' + sqT_even'). -/
theorem E32_affine_count_mod4_clean (p : ℕ) [hF : Fact p.Prime] (h4 : p % 4 = 1) :
    (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1).card % 4 = 3 := by
  have h2 : p ≠ 2 := by omega
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun xy : ZMod p × ZMod p =>
    xy.2 ^ 2 = xy.1 ^ 3 - xy.1) (fun xy => xy.2 = 0)
  rw [Finset.filter_filter, Finset.filter_filter] at hsplit
  have h3 : (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1 ∧ xy.2 = 0).card = 3 := by
    have e : (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1 ∧ xy.2 = 0) =
        (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 = 0 ∧ xy.2 ^ 2 = xy.1 ^ 3 - xy.1) := by
      ext xy; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact and_comm
    rw [e]; exact E32_yzero_card p h2
  rw [h3, E32_ynz_card' p h2] at hsplit
  have he := sqT_even' p h4
  omega

#print axioms E32_affine_count_mod4_clean
