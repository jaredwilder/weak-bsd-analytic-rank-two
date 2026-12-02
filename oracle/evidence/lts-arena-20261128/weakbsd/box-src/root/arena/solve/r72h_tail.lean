
/- /solve#3 step 13: P2 PROVED attempt: x ↦ -x is a fixed-point-free involution of T (p ≡ 1 mod 4: -1 is a square,
x³-x is odd), so #T is even by Equiv.Perm.card_fixedPoints_modEq (p = 2, n = 1). -/
theorem neg_mem_sqT (p : ℕ) [hF : Fact p.Prime] (h4 : p % 4 = 1) (x : ZMod p) (hx : x ∈ sqT p) : -x ∈ sqT p := by
  unfold sqT at *
  rw [Finset.mem_filter] at *
  obtain ⟨_, hnz, ⟨r, hr⟩⟩ := hx
  have hm1 : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  obtain ⟨i, hi⟩ := hm1
  refine ⟨Finset.mem_univ _, ?_, ⟨i * r, ?_⟩⟩
  · intro h; apply hnz; linear_combination -h
  · linear_combination (-1 : ZMod p) * hr + (r * r) * hi

theorem sqT_even' (p : ℕ) [hF : Fact p.Prime] (h4 : p % 4 = 1) : (sqT p).card % 2 = 0 := by
  have h2 : p ≠ 2 := by omega
  classical
  let α := {x // x ∈ sqT p}
  let f : Function.End α := fun x => ⟨-x.1, neg_mem_sqT p h4 x.1 x.2⟩
  have hf : f ^ (2 ^ 1) = 1 := by
    funext x; apply Subtype.ext; show -(-x.1) = x.1; ring
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmod := Equiv.Perm.card_fixedPoints_modEq (α := α) (p := 2) (n := 1) hf
  have hfix : Fintype.card f.fixedPoints = 0 := by
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨x, hx⟩ => ?_⟩
    have hx' : -x.1 = x.1 := congrArg Subtype.val hx
    have h2x : (2 : ZMod p) * x.1 = 0 := by linear_combination -hx'
    have hx0 : x.1 ≠ 0 := by
      have := x.2; unfold sqT at this; rw [Finset.mem_filter] at this
      intro h; apply this.2.1; rw [h]; ring
    have h20 : (2 : ZMod p) ≠ 0 := by
      intro h
      have hc : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
      rw [ZMod.natCast_eq_zero_iff] at hc
      exact h2 ((Nat.prime_dvd_prime_iff_eq hF.out Nat.prime_two).1 hc)
    rcases mul_eq_zero.mp h2x with h | h
    · exact h20 h
    · exact hx0 h
  rw [hfix, Fintype.card_coe] at hmod
  exact hmod

#print axioms sqT_even'
