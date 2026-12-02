import Mathlib
-- 3-isogenous partner of 36a1: same point counts mod p
example : (Finset.univ.filter fun xy : ZMod 7 × ZMod 7 => xy.2^2 = xy.1^3 - 27).card = 11 := by decide
example : (Finset.univ.filter fun xy : ZMod 13 × ZMod 13 => xy.2^2 = xy.1^3 - 27).card = 11 := by decide
example : (Finset.univ.filter fun xy : ZMod 19 × ZMod 19 => xy.2^2 = xy.1^3 - 27).card = 11 := by decide
example : (Finset.univ.filter fun xy : ZMod 19 × ZMod 19 => xy.2^2 = xy.1^3 + 1).card = 11 := by decide
