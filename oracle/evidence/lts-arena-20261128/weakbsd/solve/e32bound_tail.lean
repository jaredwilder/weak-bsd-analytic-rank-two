

section E32Bound
open ArithmeticFunction

/-- any equation y² = g(x) over ZMod p has at most 2p affine solutions. -/
theorem card_sq_eq_le (p : ℕ) [Fact p.Prime] (g : ZMod p → ZMod p) :
    (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = g xy.1).card ≤ 2 * p := by
  classical
  set S := Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = g xy.1
  have hfib : ∀ x ∈ S.image Prod.fst, (S.filter fun xy => xy.1 = x).card ≤ 2 := by
    intro x _
    by_cases hne : (S.filter fun xy => xy.1 = x).Nonempty
    · obtain ⟨⟨x0, y0⟩, hm⟩ := hne
      simp only [Finset.mem_filter, S, Finset.mem_univ, true_and] at hm
      obtain ⟨hy0, rfl⟩ := hm
      refine le_trans (Finset.card_le_card (t := {(x0, y0), (x0, -y0)}) ?_) (Finset.card_le_two)
      intro ⟨x1, y1⟩ h1
      simp only [Finset.mem_filter, S, Finset.mem_univ, true_and] at h1
      obtain ⟨hy1, rfl⟩ := h1
      have : y1 ^ 2 = y0 ^ 2 := by rw [hy1, hy0]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp this with h | h <;> simp [h]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  have := Finset.card_le_mul_card_image (f := Prod.fst) (s := S) 2 hfib
  calc S.card ≤ 2 * (S.image Prod.fst).card := by linarith
    _ ≤ 2 * p := by
      have := Finset.card_le_univ (S.image Prod.fst)
      rw [ZMod.card] at this; omega

/-- |a_p(32a)| ≤ p at every prime. -/
theorem E32_ap_abs_le (p : ℕ) (hp : p.Prime) : |E32Q.LFunction p| ≤ p := by
  by_cases h2 : p = 2
  · subst h2
    have := E32_LFunction_ppow_zero 1 le_rfl
    rw [pow_one] at this; rw [this]; simp
  haveI : Fact p.Prime := ⟨hp⟩
  have hf := E32_ap_formula p hp h2
  have hc := E32_red_count_odd p h2
  simp only at hf hc
  rw [hf, hc]
  have hle := card_sq_eq_le p (fun x => x ^ 3 - x)
  push_cast
  rw [abs_le]
  constructor <;> omega

/-- THE COEFFICIENT BOUND for 32a: |a_n| ≤ n² for every n (no Hasse needed). -/
theorem E32_abs_le_sq (n : ℕ) : |E32Q.LFunction n| ≤ (n : ℤ) ^ 2 :=
  hecke_abs_le_sq E32Q.LFunction (WeierstrassCurve.LFunction_isMultiplicative E32Q)
    (fun p => if p = 2 then 0 else (p : ℤ))
    (fun p => by split_ifs <;> positivity) (fun p => by split_ifs <;> simp)
    (fun p hp => E32_ap_abs_le p hp) (fun p hp k => E32_LFunction_rec p hp k) n

end E32Bound

#print axioms E32_abs_le_sq
