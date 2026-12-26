import Mathlib

/-! The cokernel bound of the snake lemma, the second half of Mazur's control theorem: for rows
0 -> S -> H -> L and 0 -> S' -> H' -> L' (S = Sel(K_m), H = H^1(K_m), L = local terms; primed = the
Gamma-invariants over K_infty) with commuting vertical maps alpha, beta, gamma and beta surjective
(H^2(Gamma) = 0), every element of coker(alpha) is detected in ker(gamma): #coker alpha <= #ker gamma. -/

section Snake
variable {S S' H H' L L' : Type*} [AddCommGroup S] [AddCommGroup S'] [AddCommGroup H]
  [AddCommGroup H'] [AddCommGroup L] [AddCommGroup L']

theorem snake_coker_le_ker (i : S →+ H) (i' : S' →+ H') (α : S →+ S') (β : H →+ H')
    (lam : H →+ L) (lam' : H' →+ L') (γ : L →+ L')
    (hsq1 : ∀ s, β (i s) = i' (α s)) (hsq2 : ∀ h, lam' (β h) = γ (lam h))
    (hex : ∀ h, lam h = 0 → ∃ s, i s = h) (hex' : ∀ s', lam' (i' s') = 0)
    (hi' : Function.Injective i') (hβ : Function.Surjective β) [Finite γ.ker] :
    Nat.card (S' ⧸ α.range) ≤ Nat.card γ.ker := by
  classical
  choose lift hlift using fun s' => hβ (i' s')
  have hk : ∀ s', lam (lift s') ∈ γ.ker := by
    intro s'
    rw [AddMonoidHom.mem_ker, ← hsq2, hlift, hex']
  let c : S' → γ.ker := fun s' => ⟨lam (lift s'), hk s'⟩
  have key : ∀ s' t', c s' = c t' → s' - t' ∈ α.range := by
    intro s' t' h
    have h1 : lam (lift s' - lift t') = 0 := by
      rw [map_sub, sub_eq_zero]
      exact congrArg Subtype.val h
    obtain ⟨s, hs⟩ := hex _ h1
    refine ⟨s, hi' ?_⟩
    rw [← hsq1, hs]
    simp [map_sub, hlift]
  let f : S' ⧸ α.range → γ.ker := fun q => c (Quotient.out q)
  have finj : Function.Injective f := by
    intro q₁ q₂ h
    have hm := key _ _ h
    rw [← QuotientAddGroup.out_eq' q₁, ← QuotientAddGroup.out_eq' q₂, QuotientAddGroup.eq]
    have e : -Quotient.out q₁ + Quotient.out q₂ = -(Quotient.out q₁ - Quotient.out q₂) := by abel
    rw [e]
    exact α.range.neg_mem hm
  exact Nat.card_le_card_of_injective f finj

end Snake

#print axioms snake_coker_le_ker
