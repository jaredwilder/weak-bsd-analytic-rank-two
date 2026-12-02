import Mathlib
/-! /solve run 5 step 19 kbk round 1: kernel-checked point counts of y² = x³ - x over ZMod p
(positive controls for a_p = p + 1 - #E: p=5 → 7 affine (a_5 = -2), p=13 → 7 affine (a_13 = 6)). -/
theorem E32_affine_5 :
    (Finset.univ.filter (fun xy : ZMod 5 × ZMod 5 => xy.2 ^ 2 = xy.1 ^ 3 - xy.1)).card = 7 := by decide
theorem E32_affine_17 :
    (Finset.univ.filter (fun xy : ZMod 17 × ZMod 17 => xy.2 ^ 2 = xy.1 ^ 3 - xy.1)).card = 15 := by decide
theorem E32_affine_29 :
    (Finset.univ.filter (fun xy : ZMod 29 × ZMod 29 => xy.2 ^ 2 = xy.1 ^ 3 - xy.1)).card = 39 := by decide
theorem E32_affine_13 :
    (Finset.univ.filter (fun xy : ZMod 13 × ZMod 13 => xy.2 ^ 2 = xy.1 ^ 3 - xy.1)).card = 7 := by decide
