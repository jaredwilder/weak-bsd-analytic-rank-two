import FearlessSemiprimeNorm
open Complex ZMod
local instance : Fact (Nat.Prime 31) := ⟨by decide⟩
set_option maxHeartbeats 10000000
example : (∑ y : ZMod 31, quadraticChar (ZMod 31) (y^2)) = (30:ℤ) := by decide
example : (∑ y : ZMod 31, quadraticChar (ZMod 31) (1+y^2)) = (-1:ℤ) := by decide
example : ∀ a b : ZMod 31, a^2+b^2=0 → a=0 ∧ b=0 := by decide
#check AddChar.IsPrimitive
#print AddChar.IsPrimitive
#check AddChar.IsPrimitive.of_ne_one
#check Equiv.mulLeft₀
#check Equiv.mulRight₀
#check Equiv.sum_comp
