import Mathlib
#check Fintype.decidableForallFintype
#check Fintype.decidableExistsFintype
#check Fintype.decidableForallFintype'
#check Fintype.decidableExistsFintype'
#check Fintype.decidableForallFinset
#check instDecidableForallOfDecidablePred
abbrev V := ZMod 3 × ZMod 3
#synth Decidable (∃ v : V, v≠0 ∧ v=v)
#synth Decidable (∀ v : V, v≠0 → ∃ w : V, w=v)
