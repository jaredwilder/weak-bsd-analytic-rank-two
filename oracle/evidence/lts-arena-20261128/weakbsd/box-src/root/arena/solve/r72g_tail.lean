
/- /solve#3 step 13 kbk r1: the y ≠ 0 orbit count reduced to two parity facts:
(P1) #{y≠0 solutions} = 2·#T, T = {x : x³ - x is a nonzero square};  (P2) #T even (x ↦ -x free involution on T,
card_fixedPoints_modEq with p = 2). Then the affine count ≡ 3 mod 4 is PROVED from P1 + P2 + E32_yzero_card. -/
noncomputable def sqT (p : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  Finset.univ.filter fun x : ZMod p => x ^ 3 - x ≠ 0 ∧ IsSquare (x ^ 3 - x)

/-- P1 (fiber count): each x ∈ T carries exactly the two roots ±y. -/
theorem E32_ynz_card (p : ℕ) [Fact p.Prime] (h2 : p ≠ 2) :
    (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1 ∧ ¬ xy.2 = 0).card =
      2 * (sqT p).card := by
  sorry

/-- P2 (involution parity): T is even for p ≡ 1 mod 4. -/
theorem sqT_even (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 1) : (sqT p).card % 2 = 0 := by
  sorry

/-- the orbit count, ASSEMBLED from P1 + P2 (real proof). -/
theorem E32_affine_count_mod4_assembled (p : ℕ) [hF : Fact p.Prime] (h4 : p % 4 = 1) :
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
  rw [h3, E32_ynz_card p h2] at hsplit
  have he := sqT_even p h4
  omega

#print axioms E32_affine_count_mod4_assembled
