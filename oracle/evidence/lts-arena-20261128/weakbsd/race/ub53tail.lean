

/- /solve#6 step 9 shot AT THE CLOSE: B2 = E5_descent_bound, proved from the descent engine; the one
honest sorry is the precise remaining gap - the descent map δ (kernel 2E, image in 8 classes). -/

/-- GAP B2-core: the 2-descent map of E5. Pieces already CLEAN toward it: halve (ker ⊆ 2E direction),
chord_delta (multiplicative on generic chords). -/
theorem E5_descent_map : ∃ (H : Type) (_ : AddCommGroup H) (δ : E5R.E.Point →+ H),
    δ.ker = (zsmulAddGroupHom (α := E5R.E.Point) 2).range ∧
    ∃ S : Finset H, S.card = 8 ∧ ∀ g, δ g ∈ S := by
  sorry

theorem E5_descent_bound' :
    Nat.card (E5R.E.Point ⧸ (zsmulAddGroupHom (α := E5R.E.Point) 2).range) ≤ 8 := by
  obtain ⟨H, _, δ, hker, S, hS, himg⟩ := E5_descent_map
  exact hS ▸ card_quot_two_le_of_descent δ hker S himg

#print axioms E5_descent_bound'
