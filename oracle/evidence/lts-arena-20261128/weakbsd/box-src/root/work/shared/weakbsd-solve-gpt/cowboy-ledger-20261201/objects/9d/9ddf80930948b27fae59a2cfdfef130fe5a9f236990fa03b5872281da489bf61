import FormalConjectures.Millennium.BSD
/-! /solve#2 step 2 (/thinkbigger): the order-4 witness Q = (i, 1 - i) on y² = x³ - x when i² = -1, as a nonsingular
point of Mathlib's Weierstrass curve (the group LFunction counts). Probe of the Point API. -/
open WeierstrassCurve

#check @WeierstrassCurve.Affine.Point.some
#check @WeierstrassCurve.Affine.nonsingular_iff
#check @WeierstrassCurve.Affine.equation_iff
#check @WeierstrassCurve.Affine.Point.add_some
#check @WeierstrassCurve.Affine.addX
#check @WeierstrassCurve.Affine.slope_of_Y_ne

/-- y² = x³ - x as a Mathlib Weierstrass curve: a₄ = -1, all others 0. -/
def E32 (F : Type*) [Field F] : WeierstrassCurve.Affine F := ⟨0, 0, 0, -1, 0⟩

theorem E32_equation_i {F : Type*} [Field F] {i : F} (hi : i ^ 2 = -1) :
    (E32 F).Equation i (1 - i) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [E32]
  linear_combination (1 - i) * hi

theorem E32_nonsingular_i {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {i : F} (hi : i ^ 2 = -1) :
    (E32 F).Nonsingular i (1 - i) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff]
  refine ⟨E32_equation_i hi, Or.inr ?_⟩
  simp only [E32]
  intro h
  have h1 : (1 - i) ≠ 0 := by
    intro h'; have : i = 1 := by linear_combination -h'
    rw [this] at hi; exact h2 (by linear_combination hi)
  apply h1
  have : (2 : F) * (1 - i) = 0 := by linear_combination h
  exact (mul_eq_zero.mp this).resolve_left h2
