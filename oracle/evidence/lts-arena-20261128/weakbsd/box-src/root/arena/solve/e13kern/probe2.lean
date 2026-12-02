import Mathlib

instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩
#check @MulChar.IsQuadratic.comp
#check @MulChar.ringHomComp_ne_one
#check @quadraticChar_ne_one
#check @MulChar.ringHomComp_apply
#check @Fintype.sum_prod_type'
#check @Finset.sum_mul_sum
#check @Fin.sum_univ_eq_sum_range
#check @ZMod.natCast_zmod_val
#check @ZMod.intCast_mod
#check @Finset.sum_nbij'
example : quadraticChar (ZMod 13) 10 = 1 := by decide
example : quadraticChar (ZMod 13) (-1) = 1 := by decide
example : quadraticChar (ZMod 13) 2 = -1 := by decide
example : ∀ p : ZMod 13 × ZMod 13, (7 * ((p.1 + 5 * p.2) + (p.1 - 5 * p.2)), 4 * ((p.1 + 5 * p.2) - (p.1 - 5 * p.2))) = p := by decide
example (r : ℤ) (h0 : 0 ≤ r) (h1 : r < 52) : (((13 * (r % 4).toNat + 40 * (r % 13).toNat : ℕ) : ℤ) % 52) = r := by omega
