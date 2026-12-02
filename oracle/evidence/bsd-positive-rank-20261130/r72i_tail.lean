
/- /solve#3 step 13: P1 attacked: fiber count over x. -/
theorem fiber_card (p : ℕ) [hF : Fact p.Prime] (h2 : p ≠ 2) (x : ZMod p) :
    (Finset.univ.filter fun y : ZMod p => y ^ 2 = x ^ 3 - x ∧ ¬ y = 0).card =
      if x ∈ sqT p then 2 else 0 := by
  have h20 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hc : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at hc
    exact h2 ((Nat.prime_dvd_prime_iff_eq hF.out Nat.prime_two).1 hc)
  split_ifs with hx
  · unfold sqT at hx; rw [Finset.mem_filter] at hx
    obtain ⟨_, hnz, ⟨r, hr⟩⟩ := hx
    have hr0 : r ≠ 0 := by intro h; apply hnz; rw [hr, h]; ring
    have hrr : r ≠ -r := by
      intro h; apply hr0
      have : (2 : ZMod p) * r = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd h' h20
      · exact h'
    have e : (Finset.univ.filter fun y : ZMod p => y ^ 2 = x ^ 3 - x ∧ ¬ y = 0) = {r, -r} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hy, -⟩
        have : (y - r) * (y + r) = 0 := by linear_combination hy + hr
        rcases mul_eq_zero.mp this with h | h
        · left; linear_combination h
        · right; linear_combination h
      · rintro (rfl | rfl)
        · exact ⟨by rw [hr]; ring, hr0⟩
        · exact ⟨by rw [hr]; ring, neg_ne_zero.mpr hr0⟩
    rw [e, Finset.card_pair hrr]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro y - ⟨hy, hy0⟩
    apply hx
    unfold sqT; rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ⟨y, by rw [← hy]; ring⟩⟩
    intro h; apply hy0; rw [h] at hy; exact pow_eq_zero_iff (two_ne_zero) |>.mp hy

theorem E32_ynz_card' (p : ℕ) [hF : Fact p.Prime] (h2 : p ≠ 2) :
    (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1 ∧ ¬ xy.2 = 0).card =
      2 * (sqT p).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  have : ∀ x : ZMod p, ((Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1 ∧ ¬ xy.2 = 0).filter
      (fun xy => xy.1 = x)).card = if x ∈ sqT p then 2 else 0 := by
    intro x
    rw [← fiber_card p h2 x]
    refine Finset.card_bij (fun xy _ => xy.2) ?_ ?_ ?_
    · intro xy hxy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy ⊢
      obtain ⟨⟨h1, h2'⟩, h3⟩ := hxy; rw [← h3]; exact ⟨h1, h2'⟩
    · intro a ha b hb hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact Prod.ext (ha.2.trans hb.2.symm) hab
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact ⟨(x, y), by simpa using hy, rfl⟩
  simp_rw [this]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
  rw [show (Finset.univ.filter fun x : ZMod p => x ∈ sqT p) = sqT p by ext; simp]
  ring

#print axioms E32_ynz_card'
