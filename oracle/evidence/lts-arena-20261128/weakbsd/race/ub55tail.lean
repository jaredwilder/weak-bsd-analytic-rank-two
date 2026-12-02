

/- /solve#6 step 10 shot AT THE CLOSE (GAP B2 itself): E5_descent_bound from ONE sharper open core -
δ with kernel exactly 2E whose values are among 8 named classes f 0..f 7. Proved around the core. -/

/-- GAP B2-core (sharpened): pieces CLEAN toward it - halve (ker ⊆ 2E), double_squares (2E ⊆ ker,
y ≠ 0), chord_delta (δ multiplicative on generic chords). -/
theorem E5_descent_core : ∃ (H : Type) (_ : AddCommGroup H) (δ : E5R.E.Point →+ H) (f : Fin 8 → H),
    δ.ker = (zsmulAddGroupHom (α := E5R.E.Point) 2).range ∧ ∀ g, ∃ i, δ g = f i := by
  sorry

theorem E5_descent_bound_close :
    Nat.card (E5R.E.Point ⧸ (zsmulAddGroupHom (α := E5R.E.Point) 2).range) ≤ 8 := by
  classical
  obtain ⟨H, _, δ, f, hker, himg⟩ := E5_descent_core
  have hS : ∀ g, δ g ∈ Finset.univ.image f := by
    intro g; obtain ⟨i, hi⟩ := himg g; exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi.symm⟩
  calc _ ≤ (Finset.univ.image f).card := card_quot_two_le_of_descent δ hker _ hS
    _ ≤ (Finset.univ : Finset (Fin 8)).card := Finset.card_image_le
    _ = 8 := by simp

#print axioms E5_descent_bound_close
