import Mathlib
#check Int.instDecidableLT
#check Int.instDecidableLE
#check Int.decLe
#check Int.decLt
#check Int.decEq
#check Int.instDecidableEq
#check Int.decideLE
#check Int.decideLT
#check Int.ltOfNat
#synth Decidable (1:ℤ ≤ 2)
#synth Decidable (1:ℤ < 2)
#synth Decidable (1:ℤ = 2)
#synth Decidable (1:ℤ ∣ 2)
#check Bool.decide
#check decide_true
#check decide_eq_true_eq
#check instDecidableAnd
#check instDecidableOr
#check Finset.mem_filter
#check Int.toNat_of_nonneg
