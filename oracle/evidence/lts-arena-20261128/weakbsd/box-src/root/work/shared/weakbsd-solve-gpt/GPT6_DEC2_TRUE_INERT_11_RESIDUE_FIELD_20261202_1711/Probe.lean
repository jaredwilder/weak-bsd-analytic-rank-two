import Mathlib
import Mathlib.Algebra.QuadraticAlgebra.Basic
import ActualLocalQuadraticFactor
namespace LocalEleven
abbrev F121 := QuadraticAlgebra (ZMod 11) (2:ZMod 11) 0
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
#synth Field (ZMod 11)
local instance : Fact (∀ r:ZMod 11,r^2 ≠ (2:ZMod 11)+0*r) := ⟨by decide⟩
#check QuadraticAlgebra.instField
#synth Fact (∀r:ZMod 11,r^2 ≠ (2:ZMod 11)+0*r)
#synth Field F121
#check QuadraticAlgebra.re
#check QuadraticAlgebra.im
def fieldCoordsEquiv : F121 ≃ (ZMod 11 × ZMod 11) :=
{ toFun := fun z => (z.re,z.im)
  invFun := fun z => ⟨z.1,z.2⟩
  left_inv := fun ⟨_,_⟩ => rfl
  right_inv := fun ⟨_,_⟩ => rfl }
instance : Fintype F121 := Fintype.ofEquiv _ fieldCoordsEquiv.symm
#synth Fintype F121
#synth DecidableEq F121
#check WeierstrassCurve.Affine.Point
#check WeierstrassCurve.Affine.Nonsingular
#check WeierstrassCurve.Affine.Equation
#check WeierstrassCurve.Affine.equation_iff_nonsingular
#check WeierstrassCurve.IsElliptic
#check WeierstrassCurve.isElliptic_iff
#check WeierstrassCurve.Affine.Point.some
#check WeierstrassCurve.Affine.Point.zero
#check WeierstrassCurve.Affine.Point.rec
#check Finset.card_subtype
#check Fintype.card_option
#check Finset.card_filter
#check Nat.card_congr
#check Nat.card_eq_fintype_card
#eval ((Finset.univ : Finset (F121 × F121)).filter (fun xy => xy.2^2 = xy.1^3-(4:F121)*xy.1)).card
end LocalEleven
