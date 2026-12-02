import Mathlib

#check @ZMod.stdAddChar
#check @ZMod.stdAddChar_apply
#check @ZMod.toCircle_intCast
#check @ZMod.toCircle_natCast
#check @ZMod.toCircle_apply
#check @ZMod.isPrimitive_stdAddChar
#check @gaussSum_sq
#check @Circle.coe_exp
#check @quadraticChar_isQuadratic
#check @quadraticChar_sq_one
#check @quadraticChar_neg_one
#check @quadraticChar_eq_one_of_isSquare
#check @Fintype.sum_equiv
#check @Fintype.sum_prod_type
example : quadraticChar (ZMod 13) 10 = 1 := by decide
example : quadraticChar (ZMod 13) (-1) = 1 := by decide
example : quadraticChar (ZMod 13) 2 = -1 := by decide
