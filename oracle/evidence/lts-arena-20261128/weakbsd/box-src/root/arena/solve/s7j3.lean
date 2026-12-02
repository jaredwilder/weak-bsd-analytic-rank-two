import Mathlib
-- jspace: a_p sanity, 32a: a_5=-2, a_13=6, a_17=2
example : (Finset.univ.filter fun xy : ZMod 5 × ZMod 5 => xy.2^2 = xy.1^3 - xy.1).card = 7 := by decide
example : (Finset.univ.filter fun xy : ZMod 13 × ZMod 13 => xy.2^2 = xy.1^3 - xy.1).card = 7 := by decide
example : (Finset.univ.filter fun xy : ZMod 17 × ZMod 17 => xy.2^2 = xy.1^3 - xy.1).card = 15 := by decide
