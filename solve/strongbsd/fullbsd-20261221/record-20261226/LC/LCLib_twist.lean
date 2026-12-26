import OAI.NumberTheory.Transcendence.Proofs.JointPeriods

/-! LC31 (step 19, /impossible): does the library's own link between L-values of a curve over Q and the curve's
period line load in this environment, and what does it rest on?  Receipts only: no new mathematics here. -/

open OAI.NumberTheory.Transcendence.MixedTate.Twists in
#check @TwistTheorem.assembled

open OAI.NumberTheory.Transcendence.MixedTate.Twists in
#check @TwistTheorem.proportional

open OAI.NumberTheory.Transcendence.MixedTate.Twists in
#check @Adapted.values_mem

open OAI.NumberTheory.Transcendence.MixedTate.Twists in
#check @Symbols.symbol_span

#print axioms OAI.NumberTheory.Transcendence.MixedTate.Twists.TwistTheorem.assembled

#print axioms OAI.NumberTheory.Transcendence.MixedTate.Twists.Symbols.symbol_span

/-- The library's theorem, restated with no instance arguments: for a curve over Q, any two central twisted
L-values of the same sign have an ALGEBRAIC ratio. -/
theorem LC_twist_values_proportional
    (E : OAI.NumberTheory.Transcendence.Modularity.EC ℚ) (s : Fin 2) (x y : ℂ)
    (hx : x ∈ OAI.NumberTheory.Transcendence.MixedTate.Twists.values E s)
    (hy : y ∈ OAI.NumberTheory.Transcendence.MixedTate.Twists.values E s) (hn : y ≠ 0) :
    ∃ a : OAI.NumberTheory.Transcendence.qbar, x / y = (a : ℂ) := by
  have h := OAI.NumberTheory.Transcendence.MixedTate.Twists.TwistTheorem.assembled.proportional hx hy hn
  exact ⟨⟨x / y, h⟩, rfl⟩

#print axioms LC_twist_values_proportional
