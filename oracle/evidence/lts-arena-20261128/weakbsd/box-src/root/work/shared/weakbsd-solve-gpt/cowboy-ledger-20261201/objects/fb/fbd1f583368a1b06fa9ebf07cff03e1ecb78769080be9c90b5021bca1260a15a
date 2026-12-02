import Mathlib
-- thinkbigger: y^2=x^3+1 (36a1) a_p sanity: a_7=-4, a_13=2, a_5=0 (supersingular)
example : (Finset.univ.filter fun xy : ZMod 7 × ZMod 7 => xy.2^2 = xy.1^3 + 1).card = 11 := by decide
example : (Finset.univ.filter fun xy : ZMod 13 × ZMod 13 => xy.2^2 = xy.1^3 + 1).card = 11 := by decide
example : (Finset.univ.filter fun xy : ZMod 5 × ZMod 5 => xy.2^2 = xy.1^3 + 1).card = 5 := by decide
