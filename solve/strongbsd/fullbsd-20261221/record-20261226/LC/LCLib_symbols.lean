import OAI.NumberTheory.Transcendence.MixedTate.Twists.Symbols

/-! LC31 (step 19, /impossible): kernel receipt for the library's own lemma that every modular symbol of a newform
with rational coefficients lies in the RATIONAL span of its Betti period vector. Receipts only. -/

open OAI.NumberTheory.Transcendence.MixedTate.Twists in
#check @Symbols.symbol_span

open OAI.NumberTheory.Transcendence.MixedTate.Twists in
#check @Symbols.period_span

#print axioms OAI.NumberTheory.Transcendence.MixedTate.Twists.Symbols.symbol_span
