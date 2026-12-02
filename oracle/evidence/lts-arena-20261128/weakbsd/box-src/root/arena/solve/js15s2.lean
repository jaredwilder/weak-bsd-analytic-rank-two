import Mathlib

/-! /solve run 2 step 2 (/thinkbigger) shot: the counting bridge. On an elliptic curve over a finite
field, #Point = #(affine solutions of the equation) + 1 - so `decide` point counts (jspace5) are
exactly the `Nat.card ... Point` that the a_p bridge speaks about. -/

open WeierstrassCurve.Affine

theorem WeierstrassCurve.Affine.card_point_eq_card_equation_add_one {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (W : WeierstrassCurve.Affine F) [W.IsElliptic] :
    Nat.card W.Point = Nat.card {xy : F × F // W.Equation xy.1 xy.2} + 1 := by
  rw [Nat.card_congr W.nonsingularPointEquiv]
  have : {xy : F × F // W.Nonsingular xy.1 xy.2} ≃ {xy : F × F // W.Equation xy.1 xy.2} :=
    Equiv.subtypeEquivRight (fun xy => (W.equation_iff_nonsingular).symm)
  change Nat.card (Option {xy : F × F // W.Nonsingular xy.1 xy.2}) = _
  classical
  rw [Nat.card_congr this.optionCongr, Nat.card_eq_fintype_card, Fintype.card_option,
    ← Nat.card_eq_fintype_card]

/-! /solve run 2 step 15 (/jspace) shot: the point count of y² = x³ - x over F₅ as the a_p bridge reads
it - Nat.card of the elliptic curve's Point type - is 8, so a₅ = 5 + 1 - 8 = -2 at the curve level. -/

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

def E32F5 : WeierstrassCurve (ZMod 5) := ⟨0, 0, 0, -1, 0⟩

instance : E32F5.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  decide

theorem E32F5_card_point : Nat.card E32F5.toAffine.Point = 8 := by
  rw [WeierstrassCurve.Affine.card_point_eq_card_equation_add_one (W := E32F5.toAffine)]
  have e : {xy : ZMod 5 × ZMod 5 // E32F5.toAffine.Equation xy.1 xy.2} ≃
      {xy : ZMod 5 × ZMod 5 // xy.2 ^ 2 = xy.1 ^ 3 - xy.1} :=
    Equiv.subtypeEquivRight (fun xy => by
      rw [WeierstrassCurve.Affine.equation_iff]
      simp [E32F5]
      constructor <;> intro h <;> linear_combination h)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide
