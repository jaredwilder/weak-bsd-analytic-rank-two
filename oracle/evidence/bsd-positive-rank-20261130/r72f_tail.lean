
/- /solve#3 step 12: attack the orbit-count gap. Split the affine count into y = 0 (exactly 3 points: x = 0, ±1)
and y ≠ 0 (free Z/4-orbits). The y = 0 part is PROVED; OPEN at the y ≠ 0 part ≡ 0 mod 4. -/
theorem E32_yzero_card (p : ℕ) [hF : Fact p.Prime] (h2 : p ≠ 2) :
    (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 = 0 ∧ xy.2 ^ 2 = xy.1 ^ 3 - xy.1).card = 3 := by
  have h1 : (1 : ZMod p) ≠ -1 := by
    intro h
    have : (2 : ZMod p) = 0 := by linear_combination h
    have hc : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast this
    rw [ZMod.natCast_eq_zero_iff] at hc
    exact h2 ((Nat.prime_dvd_prime_iff_eq hF.out Nat.prime_two).1 hc)
  have h0 : (0 : ZMod p) ≠ 1 := zero_ne_one
  have h0' : (0 : ZMod p) ≠ -1 := by intro h; exact h0 (by linear_combination -h)
  have hset : (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 = 0 ∧ xy.2 ^ 2 = xy.1 ^ 3 - xy.1) =
      {((0 : ZMod p), (0 : ZMod p)), (1, 0), (-1, 0)} := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, h⟩
      have : x * (x - 1) * (x + 1) = 0 := by linear_combination -h
      rcases mul_eq_zero.mp this with h' | h'
      · rcases mul_eq_zero.mp h' with h'' | h''
        · left; exact ⟨h'', rfl⟩
        · right; left; exact ⟨by linear_combination h'', rfl⟩
      · right; right; exact ⟨by linear_combination h', rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> refine ⟨rfl, ?_⟩ <;> ring
  rw [hset]
  refine Finset.card_eq_three.mpr ⟨((0 : ZMod p), (0 : ZMod p)), (1, 0), (-1, 0), ?_, ?_, ?_, rfl⟩
  · intro h; exact h0 (Prod.ext_iff.mp h).1
  · intro h; exact h0' (Prod.ext_iff.mp h).1
  · intro h; exact h1 (Prod.ext_iff.mp h).1

/-- the orbit-count gap, attacked: total = 3 + (y ≠ 0 part); OPEN only at the y ≠ 0 part ≡ 0 mod 4. -/
theorem E32_affine_count_mod4' (p : ℕ) [hF : Fact p.Prime] (h4 : p % 4 = 1) :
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
  rw [h3] at hsplit
  -- GAP: the y ≠ 0 solutions split into free orbits of (x,y) ↦ (-x, i y), size 4 (i² = -1 exists, p ≡ 1 mod 4).
  have hfree : (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1 ∧ ¬ xy.2 = 0).card % 4 = 0 := by
    sorry
  omega

#print axioms E32_yzero_card
#print axioms E32_affine_count_mod4'
