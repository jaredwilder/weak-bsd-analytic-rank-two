import Mathlib
open WeierstrassCurve WeierstrassCurve.Affine
#check @Rat.isSquare_iff
#check @Int.isSquare_natCast_iff
example : ¬ IsSquare (153 : ℕ) := by decide
example : ((153 : ℚ) / 4).num = 153 := by rfl
example : ((153 : ℚ) / 4).num = 153 := by norm_num
#check @LinearIndependent.pair_iff
#check @two_zsmul
#check @Point.add_of_X_ne
#check @Point.add_self_of_Y_ne
#check @Point.add_of_Y_eq
#check @Affine.equation_iff_nonsingular
#check @Affine.slope_of_X_ne
#check @Affine.slope_of_Y_ne
#check @Affine.equation_iff
#check @LinearIndependent.fintype_card_le_finrank
#print WeierstrassCurve.toAffine
#print WeierstrassCurve.Affine.Point
