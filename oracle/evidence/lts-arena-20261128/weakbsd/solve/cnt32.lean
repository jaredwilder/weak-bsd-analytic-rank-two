import Mathlib

/-- 32a affine point counts y² = x³ - x over F_p, p ≤ 29: a_p = p - count. -/
theorem cnt32_3 : (Finset.univ.filter fun xy : ZMod 3 × ZMod 3 => xy.2 ^ 2 = xy.1 ^ 3 - xy.1).card = 3 := by decide
theorem cnt32_5 : (Finset.univ.filter fun xy : ZMod 5 × ZMod 5 => xy.2 ^ 2 = xy.1 ^ 3 - xy.1).card = 7 := by decide
theorem cnt32_13 : (Finset.univ.filter fun xy : ZMod 13 × ZMod 13 => xy.2 ^ 2 = xy.1 ^ 3 - xy.1).card = 7 := by decide
theorem cnt32_29 : (Finset.univ.filter fun xy : ZMod 29 × ZMod 29 => xy.2 ^ 2 = xy.1 ^ 3 - xy.1).card = 39 := by
  decide +kernel

#print axioms cnt32_29
